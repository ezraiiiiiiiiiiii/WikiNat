// ==UserScript==
// @name         iNat → Commons → enwiki infobox
// @namespace    inat.commons-infobox
// @version      15.35
// @description  On iNaturalist observations: preview the enwiki infobox image for the taxon, and with one click upload any observation photo to Commons (inat2wiki format) and set it as the infobox image. On Commons file pages: button to set the file as the infobox image of the article named after its category.
// @match        https://www.inaturalist.org/*
// @match        https://inaturalist.org/*
// @match        https://commons.wikimedia.org/*
// @match        https://en.wikipedia.org/*
// @homepageURL  https://github.com/ezraiiiiiiiiiiii/WikiNat
// @updateURL    https://raw.githubusercontent.com/ezraiiiiiiiiiiii/WikiNat/main/inat-commons-infobox.user.js
// @downloadURL  https://raw.githubusercontent.com/ezraiiiiiiiiiiii/WikiNat/main/inat-commons-infobox.user.js
// @run-at       document-start
// @grant        GM.xmlHttpRequest
// @grant        GM_xmlhttpRequest
// @grant        GM.registerMenuCommand
// @grant        GM_registerMenuCommand
// @grant        GM_getValue
// @grant        GM_setValue
// @connect      api.inaturalist.org
// @connect      inaturalist-open-data.s3.amazonaws.com
// @connect      static.inaturalist.org
// @connect      commons.wikimedia.org
// @connect      upload.wikimedia.org
// @connect      en.wikipedia.org
// @connect      www.wikidata.org
// @connect      query.wikidata.org
// @connect      www.inaturalist.org
// @connect      cdn.jsdelivr.net
// ==/UserScript==

(() => {
  'use strict';

  const CONFIG = {
    // Commons page → enwiki: true saves on arrival; false shows a confirm bar (Enter saves).
    autoSave: false,
    openInNewTab: false,
    // When replacing an existing image, blank image_caption / image_alt (they described the old image).
    blankCaptionOnReplace: true,
    // Extra categories added to every upload, e.g. ['Media uploaded with inat2wiki'].
    extraCategories: [],
    // Start the iNaturalist observation-page panel collapsed.
    panelCollapsed: false,
    // Hover popups on any link to an observation (grid/list views etc.).
    hoverPopups: true,
    hoverDelayMs: 350,   // how long to rest on a card before the popup opens
    hideDelayMs: 300,    // grace period for moving the mouse from the card into the popup
    // Optional extras (the single-click buttons work regardless):
    renderTemplates: true,   // render {{Multiple image}}, {{CSS image crop}} etc. in the preview
    dragToSet: true,         // drag photos into a {{Multiple image}}-style set
    moreOptions: true,       // show the "More options" section (add below infobox, Commons-only upload)
    moreOptionsOpen: true,   // start with "More options" expanded
    arrangementEditor: true, // edit the infobox's images and captions as tiles; changes are saved with one button
    clearTalkFlags: true,    // after adding the first image, remove needs-photo=yes / needs-image=yes from the talk page's WikiProject banners
    badges: true,            // coloured dots on observation cards (grid/list views)
    licenseFilter: true,     // "Wikimedia-compatible only" option in the iNaturalist search filters
    wikiDialog: true,        // on Wikipedia taxon articles: hover the infobox to add photos from iNaturalist and Commons
    badgeFilter: true,       // "Wikipedia mode" box on the iNaturalist search page: results limited to taxa with the chosen Wikipedia statuses
    // Orange dot below this width. MOS:IMAGE sets no minimum file size; lead images display at up to
    // upright=1.2 (300px at the default 250px base) and a thumbnail can't be larger than its file.
    minImageWidth: 300,
    // MOS:ANIMATION: a GIF in an article must be 5 seconds or shorter (longer ones need converting to video).
    maxGifSeconds: 5,
    convertLongGifs: true,   // convert longer GIFs to lossless WebM video (instead of refusing them for articles)
    // If the lossless encoder can't run: upload the GIF, plus a highest-quality (lossy) WebM linked to it, and use the WebM.
    lossyFallback: true,
    structuredData: true,    // add depicts/license/source/creator/caption to new Commons uploads
    // Status cards (bottom left): finished cards tuck away after this many seconds; "Show earlier" brings them back.
    toastSeconds: 6,
    queueSaveGapSec: 5,      // photo queue: minimum seconds between approvals' uploads and edits (keeps a fast streak at a human pace)
    errorToastSeconds: 15,
    thankMessage: (title, url) => `Thanks for sharing this photo under an open license! It now illustrates the Wikipedia article “${title}”: ${url}`,
    enSummary: (file, obsId, kind = 'infobox') =>
      `${{ infobox: 'Set infobox image to', set: 'Update infobox image set with', below: 'Add image', move: 'Move from article body to infobox:' }[kind]} [[:File:${file}]]`
      + (obsId ? ` (iNaturalist observation ${obsId})` : ' (from Commons)'),
    commonsSummary: obsId => obsId ? `Uploaded from iNaturalist observation ${obsId}` : 'Uploaded from iNaturalist',
  };

  // The minimum image width can be changed from the filter box on iNaturalist search pages (kept in this browser).
  const MINW_KEY = 'inatInfobox.minImageWidth';
  try { const v = parseInt(localStorage.getItem(MINW_KEY), 10); if (v > 0) CONFIG.minImageWidth = v; } catch (e) {}

  const LICENSES = { 'cc-by': 'cc-by-4.0', 'cc-by-sa': 'cc-by-sa-4.0', 'cc0': 'cc-zero' };

  // Observers tagged (K in the photo queue) as having killed animals for their observations. Their photos are outlined
  // in red and greyed, placed last, and need a confirmation before use. Keyed by iNaturalist user id; each entry
  // keeps the observation the tag was made for.
  const KILL_KEY = 'inatInfobox.killers';
  // Kept in the userscript manager's storage so Wikipedia and iNaturalist share one list (localStorage is per site;
  // anything tagged there before is merged in once).
  const gmOk = typeof GM_getValue === 'function' && typeof GM_setValue === 'function';
  // Articles sent from Wikipedia mode (on iNaturalist) to the photo queue (on Wikipedia), through the userscript
  // manager's storage, which both sites share.
  const SENT_KEY = 'inatInfobox.sentToQueue', QUEUE_PAGE_NAME = 'Special:BlankPage/iNat-queue';
  const sentList = () => { try { return gmOk ? JSON.parse(GM_getValue(SENT_KEY, 'null')) : null; } catch (e) { return null; } };
  let killMemo = null, killMemoAt = 0;   // read at most every 2 s (thumbnails ask once each)
  const killRead = () => {
    if (killMemo && Date.now() - killMemoAt < 2000) return killMemo;
    let m = {};
    try { m = gmOk ? JSON.parse(GM_getValue(KILL_KEY, '{}')) : JSON.parse(localStorage.getItem(KILL_KEY) || '{}'); } catch (e) {}
    if (gmOk) try {
      const old = localStorage.getItem(KILL_KEY);
      if (old) { m = { ...JSON.parse(old), ...m }; GM_setValue(KILL_KEY, JSON.stringify(m)); localStorage.removeItem(KILL_KEY); }
    } catch (e) {}
    killMemo = m; killMemoAt = Date.now();
    return m;
  };
  const killWrite = m => {
    killMemo = m; killMemoAt = Date.now(); try { gmOk ? GM_setValue(KILL_KEY, JSON.stringify(m)) : localStorage.setItem(KILL_KEY, JSON.stringify(m)); } catch (e) {} };
  const killers = {
    all() { return killRead(); },
    of(user) { return user?.id != null ? this.all()[String(user.id)] || null : null; },
    tag(user, obsId) { const m = this.all(); m[String(user.id)] = { login: user.login || '', name: user.name || '', obs: String(obsId), t: Date.now() }; killWrite(m); },
    untag(userId) { const m = this.all(); delete m[String(userId)]; killWrite(m); },
  };
  // Observers whose photos you've put on articles (queue, Wikipedia dialog, iNaturalist panel), with counts. Shared
  // across sites like the tags above.
  const USED_KEY = 'inatInfobox.usedObservers';
  const usedObservers = {
    all() { try { return JSON.parse(gmOk ? GM_getValue(USED_KEY, '{}') : localStorage.getItem(USED_KEY) || '{}'); } catch (e) { return {}; } },
    credit(users) {
      const m = this.all();
      for (const u of users) {
        if (u?.id == null) continue;
        const k = String(u.id), e = m[k] || { login: u.login || '', name: u.name || '', n: 0 };
        e.n++; e.last = Date.now(); e.login = u.login || e.login;
        m[k] = e;
      }
      try { gmOk ? GM_setValue(USED_KEY, JSON.stringify(m)) : localStorage.setItem(USED_KEY, JSON.stringify(m)); } catch (e) {}
    },
    count(u) { return u?.id != null ? this.all()[String(u.id)]?.n || 0 : 0; },
  };
  // Blocked observers: their photos are never offered or uploaded (queue, Wikipedia dialog, iNaturalist panel,
  // Wikipedia mode). Shared across sites.
  const BLOCK_KEY = 'inatInfobox.blockedObservers';
  const blocked = {
    all() {
      let m = {};
      try { m = JSON.parse(gmOk ? GM_getValue(BLOCK_KEY, '{}') : localStorage.getItem(BLOCK_KEY) || '{}'); } catch (e) {}
      return m;
    },
    save(m) { try { gmOk ? GM_setValue(BLOCK_KEY, JSON.stringify(m)) : localStorage.setItem(BLOCK_KEY, JSON.stringify(m)); } catch (e) {} },
    list() { return Object.entries(this.all()).filter(([k]) => k !== '_seeded').map(([id, v]) => ({ id, ...v })); },
    of(user) { return user?.id != null ? this.all()[String(user.id)] || null : null; },
    // Taxon photos carry no user, only "(c) Name, some rights reserved".
    byAttribution(photo) { const a = photo?.attribution || ''; return a ? this.list().find(b => b.name && a.includes(b.name)) || null : null; },
    add(user, reason) { const m = this.all(); m[String(user.id)] = { login: user.login || '', name: decodeEntities(user.name || ''), reason: reason || '', t: Date.now() }; this.save(m); },
    remove(id) { const m = this.all(); delete m[String(id)]; this.save(m); },
  };
  const KILL_STYLE = 'outline:3px solid #d33;outline-offset:-3px;filter:grayscale(1);opacity:.55';
  const killNote = k => `<b>${esc(k.login || 'This observer')}</b> is tagged as having killed animals for an observation: <a href="https://www.inaturalist.org/observations/${esc(k.obs)}" target="_blank">observation ${esc(k.obs)}</a>`;
  // A blocking yes/no box (Escape or a click outside cancels).
  // opts.yesKey: a key that also confirms; buttons with data-kval resolve with that JSON value, and their data-kkey
  // key presses them. opts.wide: no 520 px width limit.
  function confirmModal(title, bodyHtml, yesLabel, color = '#d33', opts = {}) {
    return new Promise(res => {
      const ov = document.createElement('div');
      ov.style.cssText = 'position:fixed;inset:0;background:rgba(0,0,0,.45);z-index:2147483646;display:flex;align-items:center;justify-content:center;font:14px sans-serif';
      ov.innerHTML = `<div style="background:#fff;color:#202122;max-width:${opts.wide ? '95vw' : '520px'};max-height:85vh;overflow:auto;padding:16px 18px;border-radius:4px;border-top:4px solid ${color};box-shadow:0 4px 24px rgba(0,0,0,.3)">
        <div style="font-weight:bold;margin-bottom:6px">${title}</div>
        ${bodyHtml}
        <div style="display:flex;gap:8px;justify-content:flex-end;margin-top:12px">
          <button data-kno style="padding:6px 14px;border:1px solid #a2a9b1;border-radius:3px;background:#f8f9fa;cursor:pointer;font:bold 14px sans-serif">Cancel</button>
          <button data-kyes style="padding:6px 14px;border:1px solid ${color};border-radius:3px;background:${color};color:#fff;cursor:pointer;font:bold 14px sans-serif">${yesLabel}</button></div></div>`;
      const done = v => { ov.remove(); removeEventListener('keydown', key, true); res(v); };
      const key = e => {
        if (e.key === 'Escape') { e.preventDefault(); e.stopPropagation(); done(false); return; }
        const kb = [...ov.querySelectorAll('[data-kkey]')].find(b => b.dataset.kkey === e.key);
        if (kb) { e.preventDefault(); e.stopPropagation(); done(JSON.parse(kb.dataset.kval)); return; }
        if (opts.yesKey && e.key === opts.yesKey) { e.preventDefault(); e.stopPropagation(); done(true); return; }
        if (/^[a-z0-9]$/i.test(e.key)) e.stopPropagation();
      };
      addEventListener('keydown', key, true);
      ov.querySelector('[data-kno]').onclick = () => done(false);
      ov.querySelector('[data-kyes]').onclick = () => done(true);
      for (const b of ov.querySelectorAll('[data-kval]')) b.onclick = () => done(JSON.parse(b.dataset.kval));
      ov.onclick = e => { if (e.target === ov) done(false); };
      document.body.append(ov);
      ov.querySelector('[data-kno]').focus();
    });
  }
  // Confirmation before using a photo by a tagged observer. users: iNaturalist user objects (repeats are fine).
  function killerConfirm(users) {
    const tagged = [...new Map(users.map(u => [String(u?.id), killers.of(u)]).filter(([, k]) => k)).values()];
    if (!tagged.length) return Promise.resolve(true);
    return confirmModal('Photo from a tagged observer', tagged.map(k => `<div style="margin-bottom:6px">${killNote(k)}.</div>`).join(''), 'Use it anyway');
  }

  // Files on Commons of this taxon credited to this observer (their own uploads, often larger): one Commons search
  // per name (display name and login), kept for the session. Different files only; identical ones are caught later.
  const dupeCache = new Map();
  function observerFiles(taxonName, user) {
    const names = [...new Set([decodeEntities(user?.name || ''), user?.login || ''].map(x => x.trim()).filter(x => x.length > 2))];
    if (!taxonName || !names.length) return Promise.resolve([]);
    const key = taxonName + '|' + names.join('|');
    if (!dupeCache.has(key)) dupeCache.set(key, (async () => {
      const out = new Set();
      for (const n of names) {
        const r = await commons.get({ action: 'query', list: 'search', srnamespace: 6, srlimit: 8, srprop: '', srsearch: `"${taxonName}" "${n}"` }).catch(() => null);
        for (const x of r?.query?.search || []) out.add(x.title.replace(/^File:/, ''));
      }
      return [...out];
    })());
    return dupeCache.get(key);
  }
  // Distribution maps: files in Category:Distributional maps of organisms or any of its subcategories are left out
  // of the Commons choices. The tree is too large to list, so each file's categories are followed upward through
  // parents whose names mention maps (at most 10 levels) until the root is reached or not. Answers are kept.
  const MAP_ROOT = 'Category:Distributional maps of organisms', MAPCAT_KEY = 'inatInfobox.mapCats';
  let mapMemo = null;
  async function mapFiles(fileTitles) {
    mapMemo ||= new Map(Object.entries(lsGet(MAPCAT_KEY, {})).map(([k, v]) => [k, !!v]));
    const files = fileTitles.map(f => /^File:/.test(f) ? f : 'File:' + f), fileCats = new Map(), parents = new Map();
    const cats = async titles => {
      const out = new Map();
      for (let k = 0; k < titles.length; k += 50) {
        let cont = {};
        while (cont) {
          const r = await commons.get({ action: 'query', prop: 'categories', cllimit: 'max', titles: titles.slice(k, k + 50).join('|'), ...cont });
          for (const pg of r.query?.pages || []) out.set(pg.title, [...(out.get(pg.title) || []), ...(pg.categories || []).map(c => c.title)]);
          cont = r.continue || null;
        }
      }
      return out;
    };
    for (const [t, cs] of await cats(files)) fileCats.set(t, cs);
    let frontier = [...new Set([...fileCats.values()].flat())].filter(c => c !== MAP_ROOT && !mapMemo.has(c) && /map/i.test(c));
    for (let depth = 0; depth < 10 && frontier.length; depth++) {
      const got = await cats(frontier);
      for (const [c, ps] of got) parents.set(c, ps);
      frontier = [...new Set([...got.values()].flat())].filter(c => c !== MAP_ROOT && !mapMemo.has(c) && !parents.has(c) && /map/i.test(c));
    }
    const verdict = (c, seen = new Set()) => {
      if (c === MAP_ROOT) return true;
      if (mapMemo.has(c)) return mapMemo.get(c);
      if (seen.has(c) || !/map/i.test(c)) return false;
      seen.add(c);
      const v = (parents.get(c) || []).some(p => verdict(p, seen));
      if (parents.has(c)) mapMemo.set(c, v);
      return v;
    };
    const out = new Set();
    for (const [t, cs] of fileCats) if (cs.some(c => verdict(c))) out.add(t.replace(/^File:/, ''));
    lsSet(MAPCAT_KEY, Object.fromEntries([...mapMemo].slice(-5000).map(([k, v]) => [k, v ? 1 : 0])));
    if (out.size) dbg(`left out as distribution maps: ${[...out].join(', ')}`);
    return out;
  }
  // A Commons file page's description as an English Wikipedia caption: from {{Information|description=…}} (or
  // {{Artwork}}/{{Photograph}}), the {{en|…}} part if there is one, else the text outside other languages' templates.
  // Links to English Wikipedia ([[w:X|Y]], [[:en:X|Y]]) are kept as links; other links keep their label; other
  // templates and markup are dropped. Empty when nothing English is left.
  // A Commons file whose description (in any language) or caption says it's a map: range and distribution maps
  // that sit in a taxon's category rather than under Distributional maps of organisms.
  const MAP_TEXT_RE = /\b(maps?|range[ -]?maps?|distribution(?:al)?|locator|verspreiding\w*|verbreitung\w*|r[ée]partition|distribuci[óo]n|distribui[çc][ãa]o|distribuzione|areal|kaart|karte|carte|mapa)\b/i;
  function describesMap(pageText, caption) {
    if (caption && MAP_TEXT_RE.test(caption)) return true;
    const ib = findInfobox(pageText || '', /^(Information|Artwork|Photograph|Specimen)$/i);
    const d = ib?.params.find(p => /^description$/i.test(p.name))?.value || '';
    return MAP_TEXT_RE.test(stripComments(d));
  }
  // Wikitext of Commons file pages, 50 a request: Map(title → text).
  async function commonsFileTexts(titles) {
    const out = new Map();
    for (let k = 0; k < titles.length; k += 50) {
      const t = await commons.get({ action: 'query', prop: 'revisions', rvprop: 'content', rvslots: 'main', titles: titles.slice(k, k + 50).join('|') });
      const back = new Map((t.query?.normalized || []).map(x => [x.to, x.from]));
      for (const pg of t.query?.pages || []) out.set(back.get(pg.title) || pg.title, pg.revisions?.[0]?.slots?.main?.content || '');
    }
    return out;
  }
  function commonsFileDescription(pageText) {
    const ib = findInfobox(pageText || '', /^(Information|Artwork|Photograph|Specimen)$/i);
    let d = ib?.params.find(p => /^description$/i.test(p.name))?.value || '';
    if (!d.trim()) return '';
    d = decodeEntities(stripComments(d));
    const tpls = topLevelTemplates(d).map(t => ({ t, name: templateName(d, t).toLowerCase() }));
    const en = tpls.find(x => x.name === 'en' || x.name === 'langswitch' && false);
    if (en) {
      const inner = d.slice(en.t.start + 2, en.t.end - 2).replace(/^\s*en\s*\|/i, '');
      d = inner.replace(/^\s*1\s*=/, '');
    } else {
      // Drop other languages' templates ({{de|…}}, {{fr|…}}, {{mld|…}} …) and any other template.
      for (const x of [...tpls].reverse()) d = d.slice(0, x.t.start) + d.slice(x.t.end);
    }
    d = d.replace(/\{\{[^{}]*\}\}/g, '')                                                   // leftover templates
      .replace(/\[\[\s*:?\s*(?:w|en|wikipedia)\s*:\s*([^\]|]+)\|([^\]]+)\]\]/gi, '[[__EN__$1|$2]]')   // English Wikipedia links kept (marked until the end)
      .replace(/\[\[\s*:?\s*(?:w|en|wikipedia)\s*:\s*([^\]|]+)\]\]/gi, '[[__EN__$1]]')
      .replace(/\[\[(?![^\]|]*\|)\s*:?[a-z-]+:[^\]]*\]\]/gi, '')                          // bare interwiki/category links
      .replace(/\[\[\s*:?[^\]|]*:[^\]|]*\|([^\]]+)\]\]/g, '$1')                           // other prefixed links: label
      .replace(/\[\[(?!(?:[^\]|]*)\|)([^\]|:]+)\]\]/g, (m, x) => /^__EN__/.test(x) ? m : x)       // Commons-local links: text
      .replace(/\[\[([^\]|:]+)\|([^\]]+)\]\]/g, (m, t, l) => /^__EN__/.test(t) ? m : l)
      .replace(/\[\[__EN__([^\]|]+)\|([^\]]+)\]\]/g, (m, t, l) => t.trim() === l.trim() ? `[[${l}]]` : `[[${t}|${l}]]`).replace(/\[\[__EN__/g, '[[')
      .replace(/\[https?:\/\/\S+\s+([^\]]+)\]/g, '$1').replace(/\[?https?:\/\/\S+\]?/g, '')
      .replace(/<\s*i\s*>([\s\S]*?)<\s*\/\s*i\s*>/gi, "''$1''").replace(/<br\s*\/?>/gi, ' ').replace(/<[^>]+>/g, '')
      .replace(/\s+/g, ' ').trim().replace(/[.\s]+$/, '');
    return d.length > 300 ? '' : d;
  }
  const commonsThumb = (f, w) => `https://commons.wikimedia.org/wiki/Special:FilePath/${encodeURIComponent(f.replace(/ /g, '_'))}?width=${w}`;
  // pick: index of the photo these files were found for, when each file gets a "Use this file instead" button.
  const dupeHtml = (files, user, pick) => `<div style="margin-bottom:6px">Commons already has ${files.length === 1 ? 'a file' : files.length + ' files'} of this taxon mentioning <b>${esc(decodeEntities(user?.name || user?.login || ''))}</b>, possibly the same photo at higher resolution:</div>
    <div style="display:flex;gap:6px;flex-wrap:wrap">${files.slice(0, 8).map(f => `<a href="https://commons.wikimedia.org/wiki/File:${esc(encodeURIComponent(f.replace(/ /g, '_')))}" target="_blank" title="${esc(f)}" style="font-size:11px;width:110px;word-break:break-all"><img src="${esc(commonsThumb(f, 110))}" style="width:110px;height:80px;object-fit:cover;border-radius:3px;display:block">${esc(f.length > 40 ? f.slice(0, 37) + '…' : f)}</a>${pick != null ? `<button data-kval="${esc(JSON.stringify({ use: { pick, file: f } }))}" style="margin-top:3px;padding:3px 6px;border:1px solid #36c;border-radius:3px;background:#36c;color:#fff;cursor:pointer;font:bold 11px sans-serif;width:110px">Use this file instead</button>` : ''}`.replace(/^<a /, '<div style="width:110px"><a ').replace(/$/, '</div>')).join('')}</div>`;
  // ----- the same picture already on Commons (another size or copy) -----
  // Among the observer's Commons files of the taxon, one with the same proportions (within 2%) whose small
  // thumbnail matches the iNaturalist photo's (16×16 grayscale, correlation 0.97 or more) is the same picture.
  // Then the queue/dialog/panel use that file instead of uploading, and when iNaturalist's original has more
  // pixels (by 5% or more) it is uploaded over it as a new version, as Commons allows for "higher-resolution
  // versions of the same file" — except for featured, quality or valued images, which stay as they are.
  // A small grayscale version (16×16 cells, each the average of 4×4 pixels) for comparing two pictures.
  async function imageVec(url) {
    const buf = await request('GET', url, { binary: true });
    const bmp = await createImageBitmap(new Blob([buf]));
    const cv = document.createElement('canvas'); cv.width = 64; cv.height = 64;
    const cx = cv.getContext('2d'); cx.drawImage(bmp, 0, 0, 64, 64);
    const d = cx.getImageData(0, 0, 64, 64).data, v = new Float64Array(256);
    for (let y = 0; y < 64; y++) for (let x = 0; x < 64; x++) { const k = (y * 64 + x) * 4; v[(y >> 2) * 16 + (x >> 2)] += d[k] * .299 + d[k + 1] * .587 + d[k + 2] * .114; }
    return v;
  }
  // Correlation of the two (1 = identical apart from brightness and contrast).
  function vecCorr(a, b) {
    const n = a.length, ma = a.reduce((s, x) => s + x, 0) / n, mb = b.reduce((s, x) => s + x, 0) / n;
    let sab = 0, saa = 0, sbb = 0;
    for (let i = 0; i < n; i++) { const x = a[i] - ma, y = b[i] - mb; sab += x * y; saa += x * x; sbb += y * y; }
    return saa && sbb ? sab / Math.sqrt(saa * sbb) : 0;
  }
  const SAME_CORR = 0.97;
  const vecCache = new Map();   // url → Promise<vector | null>
  const cachedVec = url => { if (!vecCache.has(url)) vecCache.set(url, imageVec(url).catch(() => null)); return vecCache.get(url); };

  // Add {{iNaturalist|<observation>}} to a Commons file page that lacks one (the file is the same picture as that
  // observation's photo). Placed before the first category, or at the end.
  async function addInatTemplate(file, obsId) {
    const r = await commons.get({ action: 'query', prop: 'revisions', rvprop: 'content', rvslots: 'main', titles: 'File:' + file });
    const text = r.query?.pages?.[0]?.revisions?.[0]?.slots?.main?.content;
    if (text == null || /\{\{\s*iNaturalist\s*\|/i.test(text)) return '';
    const line = `{{iNaturalist|${obsId}}}`;
    const at = text.search(/^\[\[\s*Category\s*:/mi);
    const out = at >= 0 ? text.slice(0, at) + line + '\n' + text.slice(at) : text.replace(/\s*$/, '\n') + line + '\n';
    await commons.post({ action: 'edit', title: 'File:' + file, text: out, token: await commons.token(), assert: 'user', nocreate: 1,
      summary: `Add {{iNaturalist|${obsId}}}: the same picture is on iNaturalist observation ${obsId}`, _case: 'C-TEMPLATE' });
    return ` · added {{iNaturalist|${esc(obsId)}}} to the file page`;
  }
  // ----- tone correction (T on a queue card) -----
  // ImageMagick (magick-wasm 0.0.46, the 32-bit build, from jsDelivr; about 16 MB the first time, then cached and
  // checked against its SHA-256), run in a worker so the page stays responsive. Tone correction is set by the card's
  // sliders (see magickWorkerMain). The file keeps its format and metadata; a JPEG is saved again at its own quality.
  const MAGICK = {
    base: 'https://cdn.jsdelivr.net/npm/@imagemagick/magick-wasm@0.0.46/dist/', cache: 'inat-infobox-magick-0.0.46',
    js: ['index.umd.cjs', 'pGgObk7sExPbL2T+vraB2epqVP/jr0pgTckKX15j0VM='],
    wasm: ['x86/magick.wasm', 'nU1H2MzkMXyN0sBaV9iW1x2Zr0VKxdKrUbQwWM7kF64='],
  };
  // Runs inside the worker (serialised with toString, after magick-wasm's script, which defines self['magick-wasm']).
  // params: clip (% of each end that becomes black/white), cast (0–100: how far each channel gets its own black and
  // white points, which removes colour casts; 0 = one set shared by all channels), gamma (midtones), sat (saturation
  // %), strength (% of the correction blended over the original). The black and white points are read from the
  // pixels' histograms; the changes themselves are ImageMagick's -level (per channel), -modulate and a blend.
  function magickWorkerMain() {
    let ready = null;
    self.onmessage = async ({ data }) => {
      const M = self['magick-wasm'];
      if (data.init) { ready = M.initializeImageMagick(new Uint8Array(data.init)); ready.catch(() => {}); return; }
      try {
        await ready;
        const P = { clip: 0.5, cast: 100, gamma: 1, sat: 100, strength: 100, ...(data.params || {}) };
        const crop = data.crop;   // { x0, y0, x1, y1 } fractions of the stored (unrotated) picture, or null
        const box = (W, H) => { const x = Math.max(0, Math.round(crop.x0 * W)), y = Math.max(0, Math.round(crop.y0 * H)); return new M.MagickGeometry(x, y, Math.max(1, Math.min(W, Math.round(crop.x1 * W)) - x), Math.max(1, Math.min(H, Math.round(crop.y1 * H)) - y)); };
        const send = (d, fmt, w, h) => { const out = d.slice(); self.postMessage({ id: data.id, ok: true, out: out.buffer, format: String(fmt), width: w, height: h }, [out.buffer]); };
        const head = new Uint8Array(data.img, 0, 4);
        if (head[0] === 0x47 && head[1] === 0x49 && head[2] === 0x46) {   // GIF: every frame cropped; no tone correction
          if (!crop) throw new Error('GIFs can be cropped but not tone-corrected');
          M.ImageMagick.readCollection(new Uint8Array(data.img), coll => {
            const W = coll[0].page?.width || coll[0].width, H = coll[0].page?.height || coll[0].height;
            coll.coalesce();
            const g = box(coll[0].width, coll[0].height);
            for (const f of coll) { f.crop(g); f.resetPage(); }
            coll.optimize();
            coll.write(M.MagickFormat.Gif, d => send(d, 'GIF', g.width, g.height));
          });
          return;
        }
        M.ImageMagick.read(new Uint8Array(data.img), img => {
          const fmt = img.format, q0 = img.quality;   // ImageMagick's estimate of the JPEG's quality, from its tables
          if (data.tone) img.clone(orig => {
            const w = img.width, h = img.height, n = img.channelCount, px = img.getPixels(p => p.getArea(0, 0, w, h));
            const color = n >= 3, alpha = n === 4 || n === 2;
            const H = [new Uint32Array(256), new Uint32Array(256), new Uint32Array(256)], L = new Uint32Array(256);
            let cnt = 0;
            for (let k = 0; k < px.length; k += n) {
              if (alpha && !px[k + n - 1]) continue;
              cnt++;
              if (color) { H[0][px[k]]++; H[1][px[k + 1]]++; H[2][px[k + 2]]++; L[(px[k] * 77 + px[k + 1] * 150 + px[k + 2] * 29) >> 8]++; } else L[px[k]]++;
            }
            if (!cnt) return;
            const pct = (hist, q) => { let acc = 0; for (let v = 0; v < 256; v++) { acc += hist[v]; if (acc > cnt * q) return v; } return 255; };
            const q = P.clip / 100, Llo = pct(L, q), Lhi = pct(L, 1 - q), c = P.cast / 100;
            const lvl = (lo, hi, ch) => { if (hi - lo < 1) return; const a = [new M.Percentage(lo / 2.55), new M.Percentage(hi / 2.55), P.gamma]; if (ch) img.level(...a, ch); else img.level(...a); };
            if (color) [M.Channels.Red, M.Channels.Green, M.Channels.Blue].forEach((ch, i) => lvl(Llo + (pct(H[i], q) - Llo) * c, Lhi + (pct(H[i], 1 - q) - Lhi) * c, ch));
            else lvl(Llo, Lhi);
            if (P.sat !== 100 && color) img.modulate(new M.Percentage(100), new M.Percentage(P.sat), new M.Percentage(100));
            if (P.strength < 100) img.composite(orig, M.CompositeOperator.Blend, String(100 - P.strength));
          });
          if (crop) { img.crop(box(img.width, img.height)); img.resetPage(); }
          // JPEG saved again at the original's own quality (98 if it can't be read).
          if (/^JPE?G$/i.test(String(fmt))) img.quality = q0 >= 50 && q0 <= 100 ? q0 : 98;
          img.write(fmt, d => send(d, fmt, img.width, img.height));
        });
      } catch (e) { self.postMessage({ id: data.id, ok: false, message: e.message || String(e) }); }
    };
  }
  let magickW = null, magickSeq = 0;
  const magickWait = new Map();
  function magickWorker(status) {
    magickW ||= (async () => {
      status('getting ImageMagick (about 16 MB the first time, cached afterwards)…');
      const [js, wasm] = await Promise.all([fetchVerified(MAGICK.js, MAGICK), fetchVerified(MAGICK.wasm, MAGICK)]);
      const url = URL.createObjectURL(new Blob([new TextDecoder().decode(js), `\n;(${magickWorkerMain.toString()})();`], { type: 'text/javascript' }));
      let w;
      try { w = new Worker(url); } catch (e) { throw new Error(`this page does not allow ImageMagick to run (${e.message || e})`); }
      w.onmessage = ({ data }) => { const p = magickWait.get(data.id); if (!p) return; magickWait.delete(data.id); if (data.ok) p.res(data); else p.rej(new Error(data.message)); };
      w.onerror = e => { for (const p of magickWait.values()) p.rej(new Error(e.message || 'ImageMagick stopped')); magickWait.clear(); magickW = null; try { w.terminate(); } catch (x) {} };
      w.postMessage({ init: wasm }, [wasm]);
      return w;
    })().catch(e => { magickW = null; throw e; });
    return magickW;
  }
  const MIME = { JPEG: 'image/jpeg', JPG: 'image/jpeg', PNG: 'image/png', WEBP: 'image/webp', TIFF: 'image/tiff' };
  const TONE_DEFAULTS = { strength: 100, clip: 0.5, cast: 100, gamma: 1, sat: 100 };
  const toneDesc = P => [`black and white points at the darkest and brightest ${P.clip}% ${P.cast === 100 ? 'of each colour channel separately (removes colour casts)' : P.cast ? `(${P.cast}% per colour channel, the rest shared: partial colour-cast removal)` : 'shared by all colour channels'}`,
    P.gamma !== 1 ? `midtones gamma ${P.gamma}` : '', P.sat !== 100 ? `saturation ${P.sat}%` : '', P.strength < 100 ? `applied at ${P.strength}% strength` : ''].filter(Boolean).join(', ') + ' (ImageMagick)';
  // buf: the picture's bytes (transferred to the worker). Returns { bytes, type, desc }.
  async function toneCorrect(buf, status = () => {}, params = TONE_DEFAULTS) {
    const w = await magickWorker(status);
    status('tone-correcting…');
    const id = ++magickSeq;
    const r = await new Promise((res, rej) => { magickWait.set(id, { res, rej }); w.postMessage({ id, img: buf, params, tone: true }, [buf]); });
    return { bytes: new Uint8Array(r.out), type: MIME[r.format.toUpperCase()] || 'application/octet-stream', desc: toneDesc({ ...TONE_DEFAULTS, ...params }) };
  }
  // ----- cropping (drag an edge of a photo on a queue card) -----
  // The crop is kept as fractions of the picture as you see it; the file may be stored rotated (EXIF orientation),
  // so the fractions are turned into the stored picture's before cutting.
  function jpegOrientation(b) {
    if (b[0] !== 0xFF || b[1] !== 0xD8) return 1;
    let i = 2;
    while (i + 10 < b.length && b[i] === 0xFF) {
      const m = b[i + 1], len = (b[i + 2] << 8) | b[i + 3];
      if (m === 0xDA || m === 0xD9) break;
      if (m === 0xE1 && b[i + 4] === 0x45 && b[i + 5] === 0x78 && b[i + 6] === 0x69 && b[i + 7] === 0x66) {
        const t = i + 10, le = b[t] === 0x49, u16 = o => le ? b[o] | (b[o + 1] << 8) : (b[o] << 8) | b[o + 1];
        const ifd = t + (le ? (b[t + 4] | (b[t + 5] << 8) | (b[t + 6] << 16) | (b[t + 7] << 24)) : ((b[t + 4] << 24) | (b[t + 5] << 16) | (b[t + 6] << 8) | b[t + 7])) >>> 0;
        if (ifd + 2 > b.length) return 1;
        for (let e = 0, n = u16(ifd); e < n; e++) { const o = ifd + 2 + e * 12; if (o + 10 > b.length) break; if (u16(o) === 0x0112) return u16(o + 8) || 1; }
        return 1;
      }
      i += 2 + len;
    }
    return 1;
  }
  function storedCrop(r, o) {
    const map = { 1: (x, y) => [x, y], 2: (x, y) => [1 - x, y], 3: (x, y) => [1 - x, 1 - y], 4: (x, y) => [x, 1 - y],
      5: (x, y) => [y, x], 6: (x, y) => [y, 1 - x], 7: (x, y) => [1 - y, 1 - x], 8: (x, y) => [1 - y, x] }[o] || ((x, y) => [x, y]);
    const a = map(r.x0, r.y0), b = map(r.x1, r.y1);
    return { x0: Math.min(a[0], b[0]), y0: Math.min(a[1], b[1]), x1: Math.max(a[0], b[0]), y1: Math.max(a[1], b[1]) };
  }
  // A crop goes over the upload as a new version, unless you choose "new file" on the card's crop label: then it is
  // uploaded as "… (cropped).ext", as CropTool does, with {{Extracted from}} on it and {{Image extracted}} on the
  // original, and the article uses the cropped file (COM:OVERWRITE asks for a new file for substantial crops).
  // Lossless JPEG cropping: libjpeg-turbo's transform (jpegtran -crop) compiled to WebAssembly, from the npm package
  // @smremde/jpegcropscale 1.1.0 (jsDelivr, about 1 MB, cached and checked against its SHA-256), run in a worker. The
  // compressed blocks are cut, not decoded and re-encoded, and the camera data is kept. The top-left corner moves up
  // and left to the nearest 8 or 16 px block boundary, as jpegtran requires.
  const JCROP = { base: 'https://cdn.jsdelivr.net/npm/@smremde/jpegcropscale@1.1.0/dist/worker/', cache: 'inat-infobox-jpegcrop-1.1.0',
    index: ['index.mjs', '5aNayNpI4C6aU+NGO8kAZKGPGRzaUxmmWR8n/rwkF6E='], core: ['jpeg_worker.mjs', 'o004T2WoxcucW66rBhTN/hCvO6v1TanRd7usK1IsYq8='] };
  let jcropW = null, jcropSeq = 0;
  const jcropWait = new Map();
  function jcropWorker(status) {
    jcropW ||= (async () => {
      status('getting the lossless JPEG cropper (about 1 MB the first time, cached afterwards)…');
      const [a, b] = await Promise.all([fetchVerified(JCROP.index, JCROP), fetchVerified(JCROP.core, JCROP)]);
      const dec = new TextDecoder();
      // The package's two ES modules joined into one worker script (a worker made from a blob can't import files).
      const core = dec.decode(b), idx = dec.decode(a);
      const core2 = core.replace('import.meta.url', 'self.location.href').replace(/export default Module;\s*$/, 'const create_jpeg_worker = Module;\n');
      const idx2 = idx.replace(/^import create_jpeg_worker from '\.\/jpeg_worker\.mjs';/m, '').replace(/export \{[^}]*\};?\s*$/, '');
      if (core2 === core || idx2.length === idx.length) throw new Error('the lossless cropper files changed unexpectedly');
      const main = `self.onmessage = async ({ data }) => {
        try {
          await ready;
          const input = new Uint8Array(data.img), info = getInfo(input), c = data.crop;
          const left = Math.floor(Math.max(0, c.x0 * info.width) / info.mcuWidth) * info.mcuWidth, top = Math.floor(Math.max(0, c.y0 * info.height) / info.mcuHeight) * info.mcuHeight;
          const width = Math.max(1, Math.min(info.width, Math.round(c.x1 * info.width)) - left), height = Math.max(1, Math.min(info.height, Math.round(c.y1 * info.height)) - top);
          const out = jpegtran(input, 1, left, top, height, width);
          self.postMessage({ id: data.id, ok: true, out: out.buffer, width, height, left, top, fullW: info.width, fullH: info.height }, [out.buffer]);
        } catch (e) { self.postMessage({ id: data.id, ok: false, message: e.message || String(e) }); }
      };`;
      const url = URL.createObjectURL(new Blob([core2, '\n', idx2, '\n', main], { type: 'text/javascript' }));
      let w;
      try { w = new Worker(url); } catch (e) { throw new Error(`this page does not allow the cropper to run (${e.message || e})`); }
      w.onmessage = ({ data }) => { const p = jcropWait.get(data.id); if (!p) return; jcropWait.delete(data.id); if (data.ok) p.res(data); else p.rej(new Error(data.message)); };
      w.onerror = e => { for (const p of jcropWait.values()) p.rej(new Error(e.message || 'the cropper stopped')); jcropWait.clear(); jcropW = null; try { w.terminate(); } catch (x) {} };
      return w;
    })().catch(e => { jcropW = null; throw e; });
    return jcropW;
  }
  // The edits for one photo: { tone: slider settings or null, crop: fractions as seen or null }. JPEG crop alone is
  // lossless; with tone correction, or for PNG and other formats, ImageMagick does both (PNG stays lossless; JPEG is
  // re-encoded once at the original's quality). GIFs (every frame) can be cropped, not tone-corrected.
  async function editImage(buf, edit, status = () => {}) {
    const b = new Uint8Array(buf), jpeg = b[0] === 0xFF && b[1] === 0xD8, gif = b[0] === 0x47 && b[1] === 0x49 && b[2] === 0x46;
    const crop = edit.crop ? storedCrop(edit.crop, jpeg ? jpegOrientation(b) : 1) : null;
    const tone = gif ? null : edit.tone;
    const parts = [];
    if (tone) parts.push('tone correction: ' + toneDesc({ ...TONE_DEFAULTS, ...tone }));
    if (jpeg && crop && !tone) {
      const w = await jcropWorker(status);
      status('cropping losslessly…');
      const id = ++jcropSeq;
      const r = await new Promise((res, rej) => { jcropWait.set(id, { res, rej }); w.postMessage({ id, img: buf, crop }, [buf]); });
      parts.push(`lossless crop to ${r.width}×${r.height} from ${r.fullW}×${r.fullH} (jpegtran)`);
      return { bytes: new Uint8Array(r.out), type: 'image/jpeg', desc: parts.join('; '), width: r.width, height: r.height, gifTone: false };
    }
    const w = await magickWorker(status);
    status(tone && crop ? 'tone-correcting and cropping…' : crop ? 'cropping…' : 'tone-correcting…');
    const id = ++magickSeq;
    const r = await new Promise((res, rej) => { magickWait.set(id, { res, rej }); w.postMessage({ id, img: buf, params: tone || {}, tone: !!tone, crop }, [buf]); });
    if (crop) parts.push(`${jpeg ? 'crop' : 'lossless crop'} to ${r.width}×${r.height}${gif ? ', every frame' : ''} (ImageMagick)`);
    return { bytes: new Uint8Array(r.out), type: MIME[r.format.toUpperCase()] || 'application/octet-stream', desc: parts.join('; '), width: r.width, height: r.height, gifTone: gif && !!edit.tone };
  }
  // After a fresh upload: the edited picture (tone correction and/or crop) goes over the file as a new version, the
  // iNaturalist original staying as the first version in the file history, with {{Retouched picture}} added. A
  // crop marked "new file" is instead a new file. Returns { html, file }: file is the one the article uses.
  const fileText = async f => (await commons.get({ action: 'query', prop: 'revisions', rvprop: 'content', rvslots: 'main', titles: 'File:' + f })).query?.pages?.[0]?.revisions?.[0]?.slots?.main?.content;
  const beforeCats = (text, line) => { const at = text.search(/^\[\[\s*Category\s*:/mi); return at >= 0 ? text.slice(0, at) + line + '\n' + text.slice(at) : text.replace(/\s*$/, '\n') + line + '\n'; };
  async function uploadBytes(filename, t, comment, code, text) {
    const form = new FormData();
    for (const [k, v] of Object.entries(tagged({ action: 'upload', filename, ignorewarnings: 1, token: await commons.token(), assert: 'user', format: 'json', formatversion: 2,
      comment, ...(text ? { text } : {}), _case: code }))) form.append(k, v);
    form.append('file', new Blob([t.bytes], { type: t.type }), filename);
    const u = checkApi(await request('POST', API.commons, { form })).upload;
    if (u?.result !== 'Success') throw new Error('not uploaded: ' + JSON.stringify(u?.warnings || u));
    return u.filename || filename;
  }
  async function retouchCommonsFile(file, origUrl, status = () => {}, edit = {}) {
    // edit.general: a file edited on its own page (Commons editor), not one just uploaded from iNaturalist.
    const kept = edit.general ? 'the unedited version is kept in the file history' : 'the unedited iNaturalist original is the previous version';
    if (!edit.tone && !edit.crop) return { html: '', file };
    status('downloading the original…');
    const t = await editImage(await request('GET', origUrl, { binary: true }), edit, status);
    const note = t.gifTone ? ' · <span style="color:#ac6600">GIF: cropped only, not tone-corrected</span>' : '';
    if (!t.desc) return { html: note, file };
    const size = `${(t.bytes.length / 1048576).toFixed(1)} MB`;
    if (edit.crop?.newFile) {   // a new file
      const ext = file.match(/\.[^.]+$/)?.[0] || '', base = file.slice(0, file.length - ext.length);
      let name = `${base} (cropped)${ext}`;
      for (let n = 2; n < 20; n++) {
        const q = await commons.get({ action: 'query', titles: 'File:' + name });
        if (q.query?.pages?.[0]?.missing) break;
        name = `${base} (cropped ${n})${ext}`;
      }
      status(`uploading the cropped file (${size})…`);
      const orig = await fileText(file) || '';
      const text = beforeCats(orig.replace(/^\{\{\s*Image extracted\b[^}]*\}\}\n?/gmi, ''), `{{Extracted from|File:${file}}}` + (edit.tone ? `\n{{Retouched picture|1=${t.desc}}}` : ''));
      const made = await uploadBytes(name, t, `Cropped from [[:File:${file}]] (${t.desc}); the uncropped file stays as it is`, 'C-CROP-NEW', text);
      if (orig) {
        try {
          const now = await fileText(file);
          await commons.post({ action: 'edit', title: 'File:' + file, text: beforeCats(now, `{{Image extracted|${made}}}`), token: await commons.token(), assert: 'user', nocreate: 1,
            summary: `Add {{Image extracted}}: [[:File:${made}]]`, _case: 'C-TEMPLATE' });
        } catch (e) { log('Image extracted', e); }
      }
      return { html: ` · cropped into a new file <a href="${esc(commonsUrl(made))}" target="_blank">${esc(made)}</a> (${esc(t.desc)})${edit.general ? '' : ', used in the article'}`, file: made, newFile: true };
    }
    status(`uploading the edited version (${size})…`);
    await uploadBytes(file, t, `${t.desc[0].toUpperCase() + t.desc.slice(1)}; ${kept}`, edit.crop ? 'C-RETOUCH-CROP' : 'C-RETOUCH');
    const text = await fileText(file);
    if (text != null && !/\{\{\s*Retouched( picture)?\s*\|/i.test(text)) {
      await commons.post({ action: 'edit', title: 'File:' + file, text: beforeCats(text, `{{Retouched picture|1=${t.desc}; ${edit.general ? 'the unedited version is kept' : 'the unedited iNaturalist original is the first version'} in the file history}}`),
        token: await commons.token(), assert: 'user', nocreate: 1, summary: `Add {{Retouched picture}}: edited version uploaded over ${edit.general ? 'the previous one' : 'the iNaturalist original'}`, _case: 'C-TEMPLATE' });
    }
    return { html: ` · edited version uploaded over it (${esc(t.desc)})${note}`, file };
  }
  // The larger iNaturalist original uploaded over a Commons file holding the same picture (not over featured,
  // quality or valued images). Returns whether it was uploaded.
  async function upgradeCommonsFile(file, obs, photo, oldW, oldH) {
    const t = await commons.get({ action: 'query', titles: 'File:' + file, prop: 'templates', tllimit: 'max',
      tltemplates: 'Template:Assessments|Template:Featured picture|Template:Quality image|Template:Valued image' });
    if (t.query?.pages?.[0]?.templates?.length) return false;
    const d = photo.original_dimensions || {};
    const up = await commons.post({ action: 'upload', filename: file, url: photo.url.replace(/\/square\./, '/original.'), ignorewarnings: 1, token: await commons.token(), assert: 'user',
      comment: `Higher-resolution version of the same picture (${d.width}×${d.height}, was ${oldW}×${oldH}) from https://www.inaturalist.org/observations/${obs.id} per [[COM:OW]]`, _case: 'C-OVERWRITE' });
    if (up.upload?.result !== 'Success') throw new Error('Commons new version stopped: ' + JSON.stringify(up.upload?.warnings || up.upload || up));
    return true;
  }
  const sameCache = new Map();   // photo id → Promise<match | null>
  function findSameOnCommons(obs, photo) {
    if (!sameCache.has(String(photo.id))) sameCache.set(String(photo.id), (async () => {
      const files = await observerFiles(obs.taxon?.name, obs.user);
      if (!files.length) return null;
      const dims = photo.original_dimensions || {};
      if (!dims.width || !dims.height) return null;
      const r = await commons.get({ action: 'query', titles: files.slice(0, 8).map(f => 'File:' + f).join('|'), prop: 'imageinfo|templates',
        iiprop: 'url|size|mime', iiurlwidth: 160, tllimit: 'max', tltemplates: 'Template:Assessments|Template:Featured picture|Template:Quality image|Template:Valued image' });
      const ar = dims.width / dims.height;
      const cands = (r.query?.pages || []).map(pg => ({ pg, ii: pg.imageinfo?.[0] }))
        .filter(({ ii }) => ii && /^image\/(jpeg|png|webp)$/.test(ii.mime) && Math.abs(ii.width / ii.height - ar) / ar < 0.02);
      if (!cands.length) return null;
      const mine = await imageVec(photo.url.replace(/\/square\./, '/small.'));
      for (const { pg, ii } of cands) {
        const theirs = await imageVec(ii.thumburl).catch(e => { dbg(`same-picture check: ${pg.title} unreadable (${e.message || e})`); return null; });
        const corr = theirs ? vecCorr(mine, theirs) : 0;
        dbg(`same-picture check: ${pg.title} matches ${corr.toFixed(3)} (same at ${SAME_CORR} or more)`);
        if (corr < SAME_CORR) continue;
        const assessed = !!pg.templates?.length, more = dims.width * dims.height, have = ii.width * ii.height;
        dbg(`same picture on Commons: ${pg.title} (${ii.width}×${ii.height}) for iNaturalist photo ${photo.id} (${dims.width}×${dims.height})`);
        return { file: pg.title.replace(/^File:/, ''), width: ii.width, height: ii.height, assessed, upgrade: !assessed && more >= have * 1.05 };
      }
      return null;
    })().catch(e => { log('same-picture check failed', e); return null; }));
    return sameCache.get(String(photo.id));
  }

  // Before an upload: picks [{ taxonName, user, obs?, photo? }]. Returns true to go ahead. A pick whose picture is
  // already on Commons needs no question (that file is used); other files by the observer still ask.
  // Answers true (upload), false (cancel) or, with canUse, { use: { pick, file } }: put that Commons file in place of
  // picks[pick] instead of uploading.
  async function dupeConfirm(picks, canUse = false) {
    const found = [];
    for (const [i, p] of picks.entries()) {
      if (p.obs && p.photo && await findSameOnCommons(p.obs, p.photo)) continue;
      const files = await observerFiles(p.taxonName, p.user); if (files.length) found.push({ ...p, files, i });
    }
    if (!found.length) return true;
    return confirmModal('This observer’s photos of this taxon are already on Commons', found.map(f => dupeHtml(f.files, f.user, canUse ? f.i : null)).join('<hr style="border:0;border-top:1px solid #eaecf0">'), 'Upload anyway', '#ac6600');
  }
  const PARAM = 'commonsInfoboxImage';
  const API = { en: 'https://en.wikipedia.org/w/api.php', commons: 'https://commons.wikimedia.org/w/api.php', wd: 'https://www.wikidata.org/w/api.php' };
  const host = location.hostname;
  // Read now, before MediaWiki rewrites the URL after following a redirect.
  const pendingFile = host === 'en.wikipedia.org' ? new URLSearchParams(location.search).get(PARAM) : null;
  const log = (...a) => console.log('[inat-infobox]', ...a);
  log('loaded on', host);

  // ---------- helpers ----------
  const domReady = () => new Promise(r =>
    document.readyState === 'loading' ? document.addEventListener('DOMContentLoaded', r, { once: true }) : r());

  const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));

  // ---------- bounded caches ----------
  // These Maps used to grow for the lifetime of the tab. A Map keeps insertion order, so dropping from
  // the front evicts the oldest entry. Anything evicted is simply fetched again when it is next needed.
  const CACHE_CAP = { art: 600, obs: 1500, preview: 60, size: 4000, item: 4000, status: 8000, badge: 8000, place: 500, p3151: 2000, gif: 200, shown: 2000 };
  const capMap = (m, n) => { while (m.size > n) m.delete(m.keys().next().value); return m; };

  // A card that has scrolled well out of the grid keeps its height but gives up its subtree, held as
  // markup until it comes back. The grid used to keep every card it had ever rendered live, each with
  // its own IntersectionObserver registration, for the whole run.
  function wmPark(card, h) {
    if (card.dataset.parked || !h) return;        // h is 0 while the grid is hidden: leave the card alone
    const a = card.querySelector('a.photo');
    if (a && !a.dataset.bg && a.style.backgroundImage && a.style.backgroundImage !== 'none') {
      a.dataset.bg = a.style.backgroundImage;
      a.style.backgroundImage = 'none';
    }
    card._html = card.innerHTML;
    card.innerHTML = '';
    card.style.height = card.style.minHeight = h + 'px';
    card.dataset.parked = '1';
  }
  function wmUnpark(card) {
    if (!card.dataset.parked) return;
    card.innerHTML = card._html || '';
    card._html = null;
    delete card.dataset.parked;
    card.style.height = card.style.minHeight = '';
    const a = card.querySelector('a.photo');
    if (a?.dataset.bg) { a.style.backgroundImage = a.dataset.bg; delete a.dataset.bg; }
  }

  // The API returns far more than anything here reads: the identification list alone carries a full
  // taxon, with its ancestors, per identifier. Observations are kept in obsCache and in a run's shown
  // list, so the bulky parts are dropped before a record is held.
  const OBS_DROP = ['identifications', 'non_owner_ids', 'comments',
    'observation_field_values', 'project_observations', 'faves', 'votes', 'quality_metrics',
    'sounds', 'outlinks', 'flags', 'application', 'observed_on_details', 'created_at_details'];
  const TAXON_DROP = ['ancestors', 'conservation_statuses', 'listed_taxa', 'taxon_photos', 'names',
    'flag_counts', 'complete_species_count', 'wikipedia_summary'];
  function trimObs(o) {
    if (!o || o._trimmed) return o;
    for (const k of OBS_DROP) delete o[k];
    // Kept small, for captions: annotations as [attribute id, value id] (not voted down), and host observation fields.
    o.annotations = (o.annotations || []).filter(a => (a.vote_score ?? 0) >= 0).map(a => ({ a: a.controlled_attribute_id, v: a.controlled_value_id }));
    o.ofvs = (o.ofvs || []).filter(f => /\bhost/i.test(f.name || '') && (f.taxon || f.value)).map(f => ({ name: f.name, value: f.value,
      taxon: f.taxon && { name: f.taxon.name, rank: f.taxon.rank, rank_level: f.taxon.rank_level } }));
    if (o.taxon) for (const k of TAXON_DROP) delete o.taxon[k];
    o._trimmed = true;
    return o;
  }

  function pageCfg(key) {
    const src = [...document.scripts].map(s => s.textContent).find(t => t.includes('RLCONF')) || '';
    const m = src.match(new RegExp('"' + key + '":("(?:[^"\\\\]|\\\\.)*"|-?\\d+|true|false|null)'));
    return m ? JSON.parse(m[1]) : undefined;
  }

  const wikiPath = title => '/wiki/' + encodeURIComponent(title.replace(/ /g, '_')).replace(/%2F/g, '/').replace(/%3A/g, ':');
  const enUrl = title => 'https://en.wikipedia.org' + wikiPath(title);
  const commonsUrl = file => 'https://commons.wikimedia.org' + wikiPath('File:' + file);
  const thumb = (file, w) => 'https://en.wikipedia.org/wiki/Special:FilePath/' + encodeURIComponent(file) + '?width=' + w;

  // iNaturalist's API allows about 60 requests a minute and answers 429 above that. Every call to it, from any part of
  // the script, goes through one budget: bursts of up to 5, refilled at one per 1.1 s. A 429 waits (30 s, then 60 s,
  // then 120 s) and tries again.
  const INAT_API = /^https:\/\/api\.inaturalist\.org\//;
  let inatTokens = 5, inatRefill = Date.now();
  let inatPausedUntil = 0, inatLimitHits = 0;     // shown by the photo queue while it waits
  // Requests to iNaturalist in flight at once. The rate limit alone let slow background requests (species counts
  // for 400 taxa can take many seconds) pile up and fill the browser's connections to the host, so a card's request,
  // though first in line here, then waited behind them. Background work gets 4; high priority may go up to 6.
  let inatInFlight = 0;
  const INAT_MAX_INFLIGHT = 4, INAT_MAX_INFLIGHT_HIGH = 6;
  // iNaturalist asks API users to stay under about 10,000 requests a day. Requests are counted per hour, kept for a
  // day, so overnight mode can stop at a budget.
  const INAT_COUNT_KEY = 'inatInfobox.inatRequests';
  function countInatRequest() {
    try {
      const h = Math.floor(Date.now() / 36e5), m = JSON.parse(localStorage.getItem(INAT_COUNT_KEY) || '{}');
      m[h] = (m[h] || 0) + 1;
      for (const k of Object.keys(m)) if (+k <= h - 24) delete m[k];
      localStorage.setItem(INAT_COUNT_KEY, JSON.stringify(m));
    } catch (e) {}
  }
  function inatRequests24h() {
    try { const h = Math.floor(Date.now() / 36e5), m = JSON.parse(localStorage.getItem(INAT_COUNT_KEY) || '{}'); return Object.entries(m).reduce((n, [k, v]) => n + (+k > h - 24 ? v : 0), 0); }
    catch (e) { return 0; }
  }
  const inatQueueInfo = () => ({ waiting: Object.values(inatWaiters).reduce((n, q) => n + q.length, 0), inFlight: inatInFlight });
  const wait = ms => new Promise(r => setTimeout(r, ms));
  // Waiting requests are served by priority: 'high' (what you're looking at now), then 'normal', then 'low' (background
  // loading), so a queue that's still loading never holds up the card on screen.
  const inatWaiters = { high: [], normal: [], low: [] };
  let inatPumping = false;
  // handle (optional): gets upgrade(priority), which moves a request still waiting here to a higher-priority line.
  function inatTurn(priority = 'normal', handle) {
    return new Promise(r => {
      let q = inatWaiters[priority] || inatWaiters.normal;
      q.push(r);
      if (handle) handle.upgrade = p => {
        const to = inatWaiters[p];
        const i = q.indexOf(r);
        if (!to || to === q || i < 0) return;      // already sent, or no change
        q.splice(i, 1); to.push(r); q = to;
        dbg(`↑ moved to ${p} priority: ${handle.label || ''}`);
        inatPump();
      };
      inatPump();
    });
  }
  async function inatPump() {
    if (inatPumping) return;
    inatPumping = true;
    for (;;) {
      const q = ['high', 'normal', 'low'].map(k => inatWaiters[k]).find(x => x.length);
      if (!q) break;
      if (inatInFlight >= (q === inatWaiters.high ? INAT_MAX_INFLIGHT_HIGH : INAT_MAX_INFLIGHT)) break;   // resumed when one finishes
      const now = Date.now();
      inatTokens = Math.min(5, inatTokens + (now - inatRefill) / 1100);
      inatRefill = now;
      if (inatTokens >= 1) { inatTokens -= 1; inatInFlight++; countInatRequest(); q.shift()(); continue; }
      await wait(Math.ceil((1 - inatTokens) * 1100));
    }
    inatPumping = false;
  }
  // Debug log: every request (queued, sent, answered, with timings) and the queue's steps, newest last. Shown in the
  // photo queue's sidebar under "Debug log".
  const DBG = [];
  function dbg(msg) {
    const d = new Date();
    DBG.push(`${d.toTimeString().slice(0, 8)}.${String(d.getMilliseconds()).padStart(3, '0')} ${msg}`);
    if (DBG.length > 400) DBG.shift();
  }
  function reqLabel(method, url) {
    try {
      const u = new URL(url);
      const host = /inaturalist/.test(u.hostname) ? 'iNat' : u.hostname.replace(/\.(wikipedia|wikimedia|wikidata)\.org$/, '').replace(/^www\./, '');
      const p = new URLSearchParams(u.search);
      for (const k of ['format', 'formatversion', 'origin', 'maxlag', 'errorformat']) p.delete(k);
      let q = [...p].map(([k, v]) => `${k}=${v.length > 60 ? v.slice(0, 57) + '…' + ` (${v.split('|').length} items)` : v}`).join(' ');
      if (q.length > 220) q = q.slice(0, 217) + '…';
      return `${method === 'GET' ? '' : method + ' '}${host}${u.pathname.replace(/^\/w\/api\.php$/, '')}${q ? ' ' + q : ''}`;
    } catch (e) { return url.slice(0, 200); }
  }
  async function request(method, url, opts = {}) {
    const label = reqLabel(method, url), t0 = Date.now();
    if (!INAT_API.test(url)) {
      try { const r = await rawRequest(method, url, opts); dbg(`✓ ${label} · ${Date.now() - t0} ms`); return r; }
      catch (e) { dbg(`✗ ${label} · ${e.message || e} · ${Date.now() - t0} ms`); throw e; }
    }
    for (let attempt = 0; ; attempt++) {
      const q0 = Date.now();
      dbg(`… queued (${opts.priority || 'normal'}) ${label}`);
      if (opts.handle) opts.handle.label = label;
      await inatTurn(opts.priority, opts.handle);
      const s0 = Date.now();
      let e;
      try { const r = await rawRequest(method, url, opts); dbg(`✓ ${label} · waited ${((s0 - q0) / 1000).toFixed(1)} s, answered in ${Date.now() - s0} ms`); return r; }
      catch (err) { e = err; dbg(`✗ ${label} · ${err.message || err}${err.status ? ' (HTTP ' + err.status + ')' : ''} · waited ${((s0 - q0) / 1000).toFixed(1)} s, failed after ${Date.now() - s0} ms`); }
      finally { inatInFlight--; inatPump(); }
      {
        if (e.status !== 429 || attempt >= 3) throw e;
        const pause = 30000 * 2 ** attempt;
        dbg(`iNaturalist rate limit (429): everything waits ${pause / 1000} s, then retry ${attempt + 1} of 3`);
        log(`iNaturalist rate limit: waiting ${pause / 1000} s`);
        inatPausedUntil = Date.now() + pause; inatLimitHits++;
        inatTokens = -pause / 1100;       // everyone else waits too
        await wait(pause);
      }
    }
  }
  function rawRequest(method, url, { body, binary, headers, json, form, timeout } = {}) {
    const fn = (typeof GM !== 'undefined' && GM.xmlHttpRequest) || GM_xmlhttpRequest;
    const opts = {
      method, url, data: form || (json ? JSON.stringify(json) : body),
      headers: { ...(json ? { 'Content-Type': 'application/json' } : body ? { 'Content-Type': 'application/x-www-form-urlencoded' } : {}), ...(headers || {}) },
      onload: r => {
        const fail = msg => { const e = new Error(msg); e.status = r.status; reject(e); };
        if (binary) return r.status === 200 ? resolve(r.response) : fail('HTTP ' + r.status + ' from ' + url);
        if (r.status === 429) return fail(`Too many requests to ${new URL(url).hostname} (HTTP 429)`);
        try { resolve(JSON.parse(r.responseText)); }
        catch (e) { fail(`Bad response from ${new URL(url).hostname} (HTTP ${r.status})`); }
      },
      onerror: () => reject(new Error('Network error: ' + new URL(url).hostname)),
      // A request that never answers would otherwise hold up everything waiting on it.
      timeout: timeout || (form ? 600000 : binary ? 300000 : 90000),
      ontimeout: () => reject(Object.assign(new Error('No answer from ' + new URL(url).hostname + ' (timed out)'), { timedOut: true })),
      onabort: () => reject(new Error('Request to ' + new URL(url).hostname + ' was cancelled')),
    };
    if (binary) opts.responseType = 'arraybuffer';
    let resolve, reject;
    const p = new Promise((a, b) => { resolve = a; reject = b; });
    fn(opts);
    return p;
  }

  const checkApi = r => { if (r.error) throw new Error(r.error.info || r.error.code); return r; };
  // Every edit and upload says which interface made it, so they can be filtered by summary: the photo queue page,
  // the dialogs on Wikipedia articles, the panels on iNaturalist, or the button on Commons file pages.
  let IFACE = /(^|\.)inaturalist\.org$/.test(location.hostname) ? 'iNat dialog interface'
    : location.hostname === 'commons.wikimedia.org' ? 'Commons button interface'
    : /^\/wiki\/Special:BlankPage\/iNat-queue\/?$/i.test(decodeURIComponent(location.pathname)) ? 'cat queue interface'
    : new URLSearchParams(location.search).has(PARAM) ? 'Commons button interface' : 'Wiki dialog interface';
  // Each summary ends "(<interface> · iNat–Commons infobox script v<version> · <case codes>)". Case codes (pass
  // _case on the request):
  //   Wikipedia  WP-IB-NEW (infobox image newly uploaded from iNaturalist), WP-IB-EXISTING (a file already on
  //              Commons: identical, the same picture, or chosen from Commons), WP-IB-UPGRADED (a Commons file just
  //              replaced by iNaturalist's larger original), WP-IB-MOVE (an image moved from the article body into
  //              the infobox), WP-BELOW (added below the infobox), WP-CAPTION (caption added), WP-TALK (photo request
  //              removed from the talk page), WP-UNDO, WP-TALK-UNDO
  //   Commons    C-UPLOAD (new file from iNaturalist), C-OVERWRITE (larger original uploaded over the same picture),
  //              C-TEMPLATE (a template added to a file page), C-SDC (structured data), C-RETOUCH (tone-corrected
  //              version uploaded over a file), C-RETOUCH-CROP (cropped, or cropped and tone-corrected, version over
  //              it), C-CROP-NEW (crop uploaded as a new file). The Commons editor (T on any file page) is
  //              "Commons editor interface".
  //   Wikidata   WD-P18 (image), WD-P10 (video), WD-P3151 (iNaturalist taxon ID), WD-UNDO
  const SCRIPT_VERSION = (typeof GM_info !== 'undefined' && GM_info.script?.version) || '?';
  const tagged = p => {
    const out = { ...p }, code = out._case;
    delete out._case;
    const tail = `(${IFACE} · iNat–Commons infobox script v${SCRIPT_VERSION}${code ? ' · ' + code : ''})`;
    for (const k of ['summary', 'comment']) if (typeof out[k] === 'string' && !out[k].includes(IFACE)) out[k] = `${out[k].slice(0, 498 - tail.length)} ${tail}`;
    return out;
  };
  // How each file came to be used (set by uploads), for the Wikipedia summary's case code.
  const fileHow = new Map();   // normalized file name → 'NEW' | 'EXISTING' | 'UPGRADED'
  const howKey = f => normFile(String(f).replace(/_/g, ' '));
  const ibCode = summary => {
    const files = [...String(summary).matchAll(/\[\[:File:([^\]|]+)/g)].map(m => howKey(m[1]));
    return [...new Set(files.map(f => 'WP-IB-' + (fileHow.get(f) || 'EXISTING')))].join('+') || '';
  };
  const wiki = name => ({
    get: p => request('GET', API[name] + '?' + new URLSearchParams({ ...p, format: 'json', formatversion: 2 })).then(checkApi),
    post: p => request('POST', API[name], { body: new URLSearchParams({ ...tagged(p), format: 'json', formatversion: 2 }).toString() }).then(checkApi),
    async token() {
      const r = await this.get({ action: 'query', meta: 'tokens', type: 'csrf' });
      const t = r.query.tokens.csrftoken;
      if (t === '+\\') throw new Error(`Not logged in on ${new URL(API[name]).hostname} (in this browser).`);
      return t;
    },
  });
  const en = wiki('en'), commons = wiki('commons'), wd = wiki('wd');

  // PARSER START
  // Taxon infoboxes only: a generic {{Infobox …}} could belong to a city or person with the same name as a taxon.
  const INFOBOX_RE = /^(speciesbox|subspeciesbox|infraspeciesbox|hybridbox|taxobox|automatic[ _]taxobox|virusbox|ichnobox|oobox)$/i;
  const CAPTION_PARAMS = ['image_caption', 'caption', 'image_alt', 'alt'];

  function skipComment(text, i) {
    if (!text.startsWith('<!--', i)) return i;
    const e = text.indexOf('-->', i + 4);
    return e < 0 ? text.length : e + 3;
  }

  function topLevelTemplates(text) {
    const out = [];
    let depth = 0, start = -1;
    for (let i = 0; i < text.length; i++) {
      const j = skipComment(text, i);
      if (j !== i) { i = j - 1; continue; }
      if (text.startsWith('{{', i)) { if (depth === 0) start = i; depth++; i++; }
      else if (text.startsWith('}}', i) && depth > 0) {
        depth--; i++;
        if (depth === 0) out.push({ start, end: i + 1 });
      }
    }
    return out;
  }

  function splitParts(text, t) {
    const parts = [];
    let dT = 0, dL = 0, segStart = t.start + 2;
    for (let i = t.start + 2; i < t.end - 2; i++) {
      const j = skipComment(text, i);
      if (j !== i) { i = j - 1; continue; }
      if (text.startsWith('{{', i)) { dT++; i++; }
      else if (text.startsWith('}}', i)) { dT--; i++; }
      else if (text.startsWith('[[', i)) { dL++; i++; }
      else if (text.startsWith(']]', i) && dL > 0) { dL--; i++; }
      else if (text[i] === '|' && dT === 0 && dL === 0) {
        parts.push({ start: segStart, end: i });
        segStart = i + 1;
      }
    }
    parts.push({ start: segStart, end: t.end - 2 });
    return parts;
  }

  const stripComments = s => s.replace(/<!--[\s\S]*?(-->|$)/g, '');
  const displayFile = s => stripComments(s).trim()
    .replace(/^\[\[/, '').replace(/^(file|image):/i, '').replace(/[|\]][\s\S]*$/, '')
    .replace(/_/g, ' ').trim();
  const normFile = s => displayFile(s).toLowerCase();

  function paramInfo(text, p) {
    const raw = text.slice(p.start, p.end);
    const m = raw.match(/^([^=]*?)=/);
    if (!m) return null;
    const valStart = p.start + m[0].length;
    const valRaw = text.slice(valStart, p.end);
    const trail = valRaw.match(/\s*$/)[0];
    const body = valRaw.slice(0, valRaw.length - trail.length);
    const lead = body.match(/^[ \t]*/)[0];
    return {
      name: stripComments(m[1]).trim().toLowerCase().replace(/ /g, '_'),
      valStart, valEnd: p.end, lead, trail, value: body.slice(lead.length), spaced: /\s$/.test(m[1]),
    };
  }

  // suffix is inserted right after the value (before the line break), e.g. a new parameter.
  function setValue(pi, newValue, suffix = '') {
    const trail = pi.value === '' && pi.lead === '' ? pi.trail.replace(/^[ \t]+/, '') : pi.trail;
    const lead = pi.lead || (newValue && pi.spaced ? ' ' : '');
    return { start: pi.valStart, end: pi.valEnd, str: (newValue ? lead + newValue : pi.lead) + suffix + trail };
  }

  function findInfobox(text, re = INFOBOX_RE) {
    const t = topLevelTemplates(text).find(t => {
      const name = stripComments(text.slice(t.start + 2, t.end - 2).split(/[|}]/)[0]).trim().replace(/_/g, ' ');
      return re.test(name);
    });
    if (!t) return null;
    const parts = splitParts(text, t);
    const template = stripComments(text.slice(parts[0].start, parts[0].end)).trim();
    const params = parts.slice(1).map(p => paramInfo(text, p)).filter(Boolean);
    return { t, parts, template, params, img: params.find(p => p.name === 'image') };
  }

  const FILE_RE = /\.(jpe?g|png|gif|svg|tiff?|webp|xcf|pdf)$/i;
  const templateName = (text, t) => stripComments(text.slice(t.start + 2, t.end - 2).split(/[|}]/)[0]).trim().replace(/_/g, ' ');

  function applyEdits(text, edits) {
    edits.sort((a, b) => b.start - a.start);
    let out = text;
    for (const e of edits) out = out.slice(0, e.start) + e.str + out.slice(e.end);
    return out;
  }

  // Returns a function that formats a new parameter in the template's existing style.
  function paramStyler(text, t, parts) {
    const multiline = text.slice(t.start, t.end).includes('\n');
    const first = parts[1] ? text.slice(parts[1].start, parts[1].end) : ' x = ';
    const sm = first.match(/^([ \t]*)[^=\n]*?([ \t]*)=([ \t]*)/);
    const pre = sm ? sm[1] : ' ', eq = sm ? (sm[2] ? ' ' : '') + '=' + sm[3] : ' = ';
    const indent = (text.slice(parts[0].start, parts[0].end).match(/\n([ \t]*)$/) || ['', ''])[1];
    return (name, val) => multiline ? `\n${indent}|${pre}${name}${eq}${val}` : `|${name}=${val}`;
  }

  // Kind of value in the image parameter: 'none' | 'file' | 'crop' (template named *crop*) | 'set' (any other template).
  function imageKind(value) {
    const v = stripComments(value).trim();
    if (!v) return 'none';
    const tpls = topLevelTemplates(v);
    if (!tpls.length) return 'file';
    return tpls.some(t => /crop/i.test(templateName(v, t))) ? 'crop' : 'set';
  }

  // Returns null (no infobox) or { template, image, raw, kind }; image is the file name for kind 'file'.
  function getInfoboxImage(text) {
    const ib = findInfobox(text);
    if (!ib) return null;
    const raw = ib.img ? stripComments(ib.img.value).trim() : '';
    const kind = imageKind(raw);
    // Speciesbox/Taxobox also have a second image slot (image2); some articles use only that one.
    const p2 = ib.params.find(p => p.name === 'image2');
    const raw2 = p2 ? stripComments(p2.value).trim() : '';
    const image2 = raw2 && imageKind(raw2) === 'file' ? displayFile(raw2) : '';
    return { template: ib.template, image: kind === 'file' ? displayFile(raw) : '', raw, kind, image2 };
  }

  // Replace the file in image2 (keeping a File: prefix), set image2_caption, blank image2_alt.
  function setInfoboxImage2(text, file, caption) {
    const ib = findInfobox(text);
    const p2 = ib && ib.params.find(p => p.name === 'image2');
    if (!p2) throw new Error('The infobox has no image2.');
    const old = stripComments(p2.value).trim();
    if (normFile(old) === normFile(file) && !caption) return text;
    const prefix = (old.match(/^(file|image):/i) || [''])[0];
    const np = paramStyler(text, ib.t, ib.parts);
    const capP = ib.params.find(p => p.name === 'image2_caption');
    const altP = ib.params.find(p => p.name === 'image2_alt');
    const edits = [setValue(p2, prefix + file, caption && !capP ? np('image2_caption', caption) : '')];
    if (caption && capP) edits.push(setValue(capP, caption));
    if (altP && stripComments(altP.value).trim()) edits.push(setValue(altP, ''));
    return applyEdits(text, edits);
  }

  // Parameters inside the templates of value v that hold a file name.
  function setFiles(v) {
    const out = [];
    for (const t of topLevelTemplates(v)) {
      const parts = splitParts(v, t);
      const params = parts.slice(1).map(p => paramInfo(v, p)).filter(Boolean);
      for (const p of params) {
        const val = stripComments(p.value).trim();
        if (!val.includes('{{') && FILE_RE.test(displayFile(val))) out.push({ t, parts, params, p, file: displayFile(val) });
      }
    }
    return out;
  }

  // Replace one file inside a {{Multiple image}}-style value; sets its captionN, blanks its altN.
  function replaceInSet(v, oldFile, newFile, caption) {
    const hit = setFiles(v).find(h => normFile(h.file) === normFile(oldFile));
    if (!hit) throw new Error(`“${oldFile}” was not found in the template.`);
    const { t, parts, params, p } = hit;
    const np = paramStyler(v, t, parts);
    const m = p.name.match(/^(?:image|photo|file)(.*)$/);
    const prefix = (stripComments(p.value).trim().match(/^(file|image):/i) || [''])[0];
    const capP = m && params.find(q => q.name === 'caption' + m[1]);
    const altP = m && params.find(q => q.name === 'alt' + m[1]);
    const edits = [setValue(p, prefix + newFile, caption && m && !capP ? np('caption' + m[1], caption) : '')];
    if (caption && capP) edits.push(setValue(capP, caption));
    if (altP && stripComments(altP.value).trim()) edits.push(setValue(altP, ''));
    return applyEdits(v, edits);
  }

  function appendTarget(v) {
    for (const t of topLevelTemplates(v)) {
      if (/crop/i.test(templateName(v, t))) continue;
      const parts = splitParts(v, t);
      const params = parts.slice(1).map(p => paramInfo(v, p)).filter(Boolean);
      const nums = params.map(p => (p.name.match(/^image(\d+)$/) || [])[1]).filter(Boolean).map(Number);
      if (nums.length) return { t, parts, params, max: Math.max(...nums) };
    }
    return null;
  }

  // Add imageN+1 (+ captionN+1, widthN+1 copied from the previous image) to a {{Multiple image}}-style value.
  function appendToSet(v, newFile, caption) {
    const at = appendTarget(v);
    if (!at) throw new Error('The template has no numbered images (image1, image2 …) to add to.');
    const { t, parts, params, max } = at;
    const n = max + 1;
    const np = paramStyler(v, t, parts);
    const last = [...params].reverse().find(p => (p.name.match(/\d+$/) || [])[0] === String(max));
    const widthP = params.find(p => p.name === 'width' + max);
    let ins = np('image' + n, newFile) + (caption ? np('caption' + n, caption) : '');
    if (widthP && stripComments(widthP.value).trim()) ins += np('width' + n, stripComments(widthP.value).trim());
    return applyEdits(v, [setValue(last, last.value, ins)]);
  }

  // Apply fn to the infobox's image value.
  function editInfoboxImageValue(text, fn) {
    const ib = findInfobox(text);
    if (!ib || !ib.img) throw new Error('No image parameter in the infobox.');
    const v = stripComments(ib.img.value).trim();
    const nv = fn(v);
    if (nv === v) return text;
    return applyEdits(text, [setValue(ib.img, nv)]);
  }

  // Current infobox caption (image_caption or caption), '' if none.
  function getInfoboxCaption(text) {
    const ib = findInfobox(text);
    const cap = ib && (ib.params.find(p => p.name === 'image_caption') || ib.params.find(p => p.name === 'caption'));
    return cap ? stripComments(cap.value).trim() : '';
  }

  // Set the infobox caption, adding image_caption after the image parameter if needed.
  function setInfoboxCaption(text, caption) {
    const ib = findInfobox(text);
    if (!ib) return text;
    const cap = ib.params.find(p => p.name === 'image_caption') || ib.params.find(p => p.name === 'caption');
    if (cap) return stripComments(cap.value).trim() === caption ? text : applyEdits(text, [setValue(cap, caption)]);
    if (!caption || !ib.img) return text;
    return applyEdits(text, [setValue(ib.img, ib.img.value, paramStyler(text, ib.t, ib.parts)('image_caption', caption))]);
  }

  // ---------- infobox image arrangement (single image or {{Multiple image}}) ----------
  // Returns { kind, items: [{ file, raw, caption, orig }], group } — orig is the image number in the original set (0 for a single image).
  // kind 'crop' / unsupported sets return items: null (edit those with the one-click buttons instead).
  function readArrangement(text) {
    const ib = findInfobox(text);
    if (!ib) return null;
    const raw = ib.img ? stripComments(ib.img.value).trim() : '';
    const kind = imageKind(raw);
    const capP = ib.params.find(p => p.name === 'image_caption') || ib.params.find(p => p.name === 'caption');
    const cap = capP ? stripComments(capP.value).trim() : '';
    // image2 (second slot) with its own caption, when it holds a plain file.
    const p2 = ib.params.find(p => p.name === 'image2');
    const raw2 = p2 ? stripComments(p2.value).trim() : '';
    const c2 = ib.params.find(p => p.name === 'image2_caption');
    const img2 = raw2 && imageKind(raw2) === 'file' ? { file: displayFile(raw2), raw: raw2, caption: c2 ? stripComments(c2.value).trim() : '' } : null;
    // Plain images use the infobox's own two slots (image / image2), each with its own caption.
    if (kind === 'none' || kind === 'file') {
      return {
        kind, mode: 'slots', items: [], group: '',
        slots: {
          image: kind === 'file' ? { file: displayFile(raw), raw, caption: cap, orig: 'image' } : null,
          image2: img2 ? { ...img2, orig: 'image2' } : null,
        },
      };
    }
    const at = kind === 'set' ? appendTarget(raw) : null;
    if (!at) return { kind, items: null, group: cap, img2 };
    const byName = Object.fromEntries(at.params.map(p => [p.name, stripComments(p.value).trim()]));
    const nums = [...new Set(at.params.map(p => (p.name.match(/^image(\d+)$/) || [])[1]).filter(Boolean).map(Number))].sort((a, b) => a - b);
    return {
      kind: 'set', group: cap, img2,
      items: nums.filter(n => byName['image' + n]).map(n => ({ file: displayFile(byName['image' + n]), raw: byName['image' + n], caption: byName['caption' + n] || '', orig: n })),
    };
  }

  // items: [{ file, raw?, caption, orig (null for new), replaced (true if a new file took the place of orig) }].
  // One item → plain image + image_caption. Two or more → {{Multiple image}} (existing template's other settings and
  // per-image extras such as width/link kept; alt dropped for replaced images) + image_caption = group.
  // img2 (optional): { file, raw?, caption, replaced? } to set image2 + image2_caption, or { remove: true } to clear them.
  function writeImage2(text, img2) {
    const ib = findInfobox(text);
    const p2 = ib.params.find(p => p.name === 'image2');
    const np = paramStyler(text, ib.t, ib.parts);
    const capP = ib.params.find(p => p.name === 'image2_caption');
    const altP = ib.params.find(p => p.name === 'image2_alt');
    if (img2.remove) {
      const edits = [p2 && setValue(p2, ''), capP && setValue(capP, ''), altP && setValue(altP, '')].filter(Boolean);
      return edits.length ? applyEdits(text, edits) : text;
    }
    const value = img2.raw && !img2.replaced ? img2.raw : img2.file;
    const edits = [];
    if (p2) edits.push(setValue(p2, value, img2.caption && !capP ? np('image2_caption', img2.caption) : ''));
    else {
      const anchor = ib.params.find(p => p.name === 'image_caption') || ib.img;
      const ins = np('image2', value) + (img2.caption ? np('image2_caption', img2.caption) : '');
      if (anchor) edits.push(setValue(anchor, stripComments(anchor.value).trim() ? anchor.value : '', ins));
      else { const at = ib.parts[0].start + text.slice(ib.parts[0].start, ib.parts[0].end).trimEnd().length; edits.push({ start: at, end: at, str: ins }); }
    }
    if (capP) edits.push(setValue(capP, img2.caption || ''));
    if (img2.replaced && altP && stripComments(altP.value).trim()) edits.push(setValue(altP, ''));
    return applyEdits(text, edits);
  }

  // slots: { image, image2 } — each { file, raw?, caption, orig ('image'|'image2'|null), replaced? }, null to empty the slot,
  // or undefined to leave it untouched. Alt text is kept only for an image that stays unchanged in its own slot.
  const SLOT_PARAMS = { image: ['image', ['image_caption', 'caption'], ['image_alt', 'alt']], image2: ['image2', ['image2_caption'], ['image2_alt']] };
  function writeSlot(text, slot, it, layout = TAXO_LAYOUT) {
    const ib = layout.any ? findAnyInfobox(text) : findInfobox(text);
    const [name, capNames, altNames] = layout.slots[slot];
    const find = names => names.map(n => ib.params.find(p => p.name === n)).find(Boolean);
    const p = find([name]), capP = find(capNames), altP = find(altNames);
    const np = paramStyler(text, ib.t, ib.parts);
    const same = it && !it.replaced && it.orig === slot;
    const value = it ? (same && it.raw ? it.raw : it.file) : '';
    const caption = it ? (it.caption || '') : '';
    const edits = [];
    if (p) edits.push(setValue(p, value, it && caption && !capP ? np(capNames[0], caption) : ''));
    else if (it) {
      const ins = np(name, value) + (caption && !capP ? np(capNames[0], caption) : '');
      // image: right after the template name; image2: after the main image's parameters.
      const mainNames = [layout.slots.image[0], ...layout.slots.image[1], ...layout.slots.image[2], 'image_upright', 'image_size'];
      const anchor = slot === 'image2'
        ? ib.params.filter(x => mainNames.includes(x.name)).sort((x, y) => y.valStart - x.valStart)[0]
        : null;
      if (anchor) edits.push(setValue(anchor, stripComments(anchor.value).trim() ? anchor.value : '', ins));
      else { const at = ib.parts[0].start + text.slice(ib.parts[0].start, ib.parts[0].end).trimEnd().length; edits.push({ start: at, end: at, str: ins }); }
    }
    if (capP && stripComments(capP.value).trim() !== caption) edits.push(setValue(capP, caption));
    if (altP && !same && stripComments(altP.value).trim()) edits.push(setValue(altP, ''));
    return edits.length ? applyEdits(text, edits) : text;
  }
  function writeSlots(text, slots, layout = TAXO_LAYOUT) {
    if (!(layout.any ? findAnyInfobox(text) : findInfobox(text))) throw new Error('No infobox found.');
    let out = text;
    for (const slot of ['image', 'image2']) if (slots[slot] !== undefined && layout.slots[slot]) out = writeSlot(out, slot, slots[slot], layout);
    return out;
  }

  // ---------- any infobox ({{Infobox …}}): which parameters hold its images ----------
  const ANY_INFOBOX_RE = /^infobox\b/i;
  const TAXO_LAYOUT = { any: false, slots: SLOT_PARAMS };
  const findAnyInfobox = text => findInfobox(text) || findInfobox(text, ANY_INFOBOX_RE);
  // Layout from the template's TemplateData (tdParams: its parameter names, or null) and the parameters in use.
  function anyLayout(text, tdParams) {
    if (findInfobox(text)) return TAXO_LAYOUT;
    const ib = findInfobox(text, ANY_INFOBOX_RE);
    if (!ib) return null;
    const known = new Set([...(tdParams || []), ...ib.params.map(p => p.name)].map(n => n.toLowerCase().replace(/ /g, '_')));
    const pick = list => list.find(n => known.has(n));
    const img = pick(['image', 'image_skyline', 'photo', 'image_name', 'img', 'image1']) || 'image';
    const slot = (name, caps, alts) => [name, [pick(caps) || caps[0]], [pick(alts) || alts[0]]];
    const i2 = pick(['image2', 'image_2']);
    return {
      any: true, template: ib.template, documented: !!tdParams,
      slots: {
        image: slot(img, [img === 'image_skyline' ? 'image_caption' : img + '_caption', 'caption', 'image_caption'], [img + '_alt', 'alt', 'image_alt']),
        image2: i2 ? slot(i2, [i2 + '_caption', 'caption2', 'image_caption2'], [i2 + '_alt', 'alt2', 'image_alt2']) : null,
      },
    };
  }
  // Current contents of the layout's slots: { image, image2 } (each { file, raw, caption, orig } or null; template: true
  // when the value is a template such as {{Multiple image}} and can't be edited as a single file).
  function readSlots(text, layout) {
    const ib = layout.any ? findAnyInfobox(text) : findInfobox(text);
    const out = {};
    for (const k of ['image', 'image2']) {
      const names = layout.slots[k];
      if (!names) { out[k] = null; continue; }
      const p = ib.params.find(x => x.name === names[0]);
      const cap = names[1].map(n => ib.params.find(x => x.name === n)).find(Boolean);
      const raw = p ? stripComments(p.value).trim() : '';
      const kind = imageKind(raw);
      out[k] = kind === 'none' ? null : kind === 'file'
        ? { file: displayFile(raw), raw, caption: cap ? stripComments(cap.value).trim() : '', orig: k }
        : { template: true, raw };
    }
    return out;
  }

  function writeArrangement(text, items, group, img2) {
    const ib = findInfobox(text);
    if (!ib) throw new Error('No taxobox found.');
    if (!items.length && !img2) throw new Error('The arrangement is empty.');
    if (!items.length) return writeImage2(text, img2);
    const raw = ib.img ? stripComments(ib.img.value).trim() : '';
    const valueOf = it => it.raw && !it.replaced ? it.raw : it.file;
    let value;
    if (items.length === 1) value = valueOf(items[0]);
    else {
      // New arrangements: no total_width (images keep their default sizes).
      let name = 'Multiple image', fixed = [['border', 'infobox'], ...(items.length > 2 ? [['perrow', '2']] : [])];
      const extras = {};          // orig number → [[base, value]]
      const after = [];           // settings that came after the images in the original template stay after them
      let indent = ' ';
      const at = imageKind(raw) === 'set' ? appendTarget(raw) : null;
      if (at) {
        name = templateName(raw, at.t);
        fixed = [];
        indent = (raw.slice(at.parts[0].start, at.parts[0].end).match(/\n([ \t]*)$/) || ['', ' '])[1] || ' ';
        let seenImage = false;
        for (const p of at.params) {
          const v = stripComments(p.value).trim();
          const m = p.name.match(/^(.*?)(\d+)$/);
          if (m && m[1] && !/^(total_?width|perrow)$/.test(p.name)) {
            seenImage = true;
            if (!['image', 'caption'].includes(m[1])) (extras[m[2]] ||= []).push([m[1], v]);
          } else (seenImage ? after : fixed).push([p.name, v]);
        }
      }
      const lines = [...fixed];
      const widthOf = n => (extras[n] || []).find(([b]) => b === 'width');
      items.forEach((it, k) => {
        const n = k + 1;
        lines.push(['image' + n, valueOf(it)]);
        if (it.caption) lines.push(['caption' + n, it.caption]);
        const ex = it.orig != null && extras[it.orig] ? extras[it.orig].filter(([b]) => !(it.replaced && b === 'alt')) : [];
        if (it.orig == null) {           // new image: copy the width of the last existing image so per-image widths stay consistent
          const last = [...items].reverse().find(x => x.orig != null && widthOf(x.orig));
          if (last) ex.push(widthOf(last.orig));
        }
        for (const [b, v] of ex) lines.push([b + n, v]);
      });
      lines.push(...after);
      value = `{{${name}\n` + lines.map(([k, v]) => `${indent}| ${k} = ${v}`).join('\n') + '\n}}';
    }
    let out;
    if (ib.img) out = applyEdits(text, [setValue(ib.img, value)]);
    else {
      const np = paramStyler(text, ib.t, ib.parts);
      const at = ib.parts[0].start + text.slice(ib.parts[0].start, ib.parts[0].end).trimEnd().length;
      out = applyEdits(text, [{ start: at, end: at, str: np('image', value) }]);
    }
    out = setInfoboxCaption(out, items.length === 1 ? (items[0].caption || '') : (group || ''));
    // alt text described the old picture: clear it when the single image changed or a set replaced it
    const changed = items.length > 1 || items[0].replaced || items[0].orig == null;
    if (changed) {
      const ib2 = findInfobox(out);
      const altP = ib2.params.find(p => p.name === 'image_alt' || p.name === 'alt');
      if (altP && stripComments(altP.value).trim()) out = applyEdits(out, [setValue(altP, '')]);
    }
    if (img2) out = writeImage2(out, img2);
    return out;
  }

  // ---------- images in the article body ----------
  // Finds a file shown in the body (outside the taxobox) as [[File:…]] or as a <gallery> line.
  // names: file names to look for (any of them). Returns { start, end, file, caption, kind: 'link'|'gallery', gallery? } or null.
  const IMG_OPTION_RE = /^\s*(thumb|thumbnail|frame|framed|frameless|border|right|left|center|centre|none|baseline|middle|sub|super|text-top|text-bottom|top|bottom|upright(\s*=?\s*[\d.]+)?|\d*(x\d+)?\s*px|(alt|link|lang|page|class|thumb|thumbnail|thumbtime|start|end|upright)\s*=[\s\S]*)\s*$/i;
  function linkParts(s) {        // split on | outside nested [[ ]] and {{ }}
    const parts = [];
    let d = 0, from = 0;
    for (let i = 0; i < s.length; i++) {
      if (s.startsWith('[[', i) || s.startsWith('{{', i)) { d++; i++; }
      else if ((s.startsWith(']]', i) || s.startsWith('}}', i)) && d > 0) { d--; i++; }
      else if (s[i] === '|' && d === 0) { parts.push(s.slice(from, i)); from = i + 1; }
    }
    parts.push(s.slice(from));
    return parts;
  }
  function findBodyFile(text, names) {
    const want = new Set(names.filter(Boolean).map(normFile));
    const ib = findAnyInfobox(text);
    const inBox = i => ib && i >= ib.t.start && i < ib.t.end;
    const inComment = i => { const o = text.lastIndexOf('<!--', i); return o >= 0 && text.indexOf('-->', o) >= i; };
    const re = /\[\[\s*(?:file|image)\s*:/gi;
    let m;
    while ((m = re.exec(text))) {
      const start = m.index;
      if (inBox(start) || inComment(start)) continue;
      let d = 0, end = -1;
      for (let i = start; i < text.length; i++) {
        if (text.startsWith('[[', i)) { d++; i++; }
        else if (text.startsWith(']]', i)) { d--; i++; if (d === 0) { end = i + 1; break; } }
      }
      if (end < 0) break;
      const parts = linkParts(text.slice(start + 2, end - 2));
      const file = displayFile(parts[0]);
      if (!want.has(normFile(file))) { re.lastIndex = end; continue; }
      const caption = [...parts.slice(1)].reverse().find(p => !IMG_OPTION_RE.test(p)) || '';
      return { start, end, file, caption: caption.trim(), kind: 'link' };
    }
    const gre = /<gallery\b[^>]*>([\s\S]*?)<\/gallery>/gi;
    while ((m = gre.exec(text))) {
      if (inBox(m.index) || inComment(m.index)) continue;
      const innerStart = m.index + m[0].indexOf('>') + 1;
      let pos = innerStart;
      for (const line of m[1].split('\n')) {
        const parts = linkParts(line);
        const file = displayFile(parts[0]);
        if (file && want.has(normFile(file))) {
          const caption = parts.slice(1).filter(p => !IMG_OPTION_RE.test(p)).join('|');
          return { start: pos, end: pos + line.length, file, caption: caption.trim(), kind: 'gallery', gallery: { start: m.index, end: m.index + m[0].length } };
        }
        pos += line.length + 1;
      }
    }
    return null;
  }
  // Every file shown in the body (outside the infobox), in order, once each: [{ file, caption }].
  function listBodyFiles(text) {
    const ib = findAnyInfobox(text);
    const inBox = i => ib && i >= ib.t.start && i < ib.t.end;
    const inComment = i => { const o = text.lastIndexOf('<!--', i); return o >= 0 && text.indexOf('-->', o) >= i; };
    const out = [], seen = new Set();
    const add = (file, caption) => { const k = normFile(file); if (file && !seen.has(k) && /\.(jpe?g|png|gif|tiff?|webp|svg|webm|ogv)$/i.test(file)) { seen.add(k); out.push({ file, caption: caption.trim() }); } };
    const re = /\[\[\s*(?:file|image)\s*:/gi;
    let m;
    while ((m = re.exec(text))) {
      const start = m.index;
      if (inBox(start) || inComment(start)) continue;
      let d = 0, end = -1;
      for (let i = start; i < text.length; i++) {
        if (text.startsWith('[[', i)) { d++; i++; }
        else if (text.startsWith(']]', i)) { d--; i++; if (d === 0) { end = i + 1; break; } }
      }
      if (end < 0) break;
      const parts = linkParts(text.slice(start + 2, end - 2));
      add(displayFile(parts[0]), [...parts.slice(1)].reverse().find(p => !IMG_OPTION_RE.test(p)) || '');
      re.lastIndex = end;
    }
    const gre = /<gallery\b[^>]*>([\s\S]*?)<\/gallery>/gi;
    while ((m = gre.exec(text))) {
      if (inBox(m.index) || inComment(m.index)) continue;
      for (const line of m[1].split('\n')) { const parts = linkParts(line); add(displayFile(parts[0]), parts.slice(1).filter(p => !IMG_OPTION_RE.test(p)).join('|')); }
    }
    return out;
  }
  // Remove a hit from findBodyFile, with its line when nothing else is on it (and the gallery when it ends up empty).
  function removeBodyFile(text, hit) {
    let { start, end } = hit;
    const ls = text.lastIndexOf('\n', start - 1) + 1;
    let le = text.indexOf('\n', end); if (le < 0) le = text.length;
    if (!text.slice(ls, start).trim() && !text.slice(end, le).trim()) { start = ls; end = Math.min(text.length, le + 1); }
    let out = text.slice(0, start) + text.slice(end);
    if (hit.kind === 'gallery') {
      const g = out.slice(hit.gallery.start).match(/^<gallery\b[^>]*>([\s\S]*?)<\/gallery>/i);
      if (g && !g[1].split('\n').some(l => displayFile(linkParts(l)[0]))) {
        out = removeBodyFile(out, { start: hit.gallery.start, end: hit.gallery.start + g[0].length, kind: 'link' });
        // A heading left with nothing under it (e.g. == Gallery ==) goes too.
        const before = out.slice(0, hit.gallery.start), h = before.match(/(^|\n)(=+)[^\n]*?\2[ \t]*\n\s*$/);
        if (h) {
          const rest = out.slice(hit.gallery.start), nx = rest.search(/\n=|^=/);
          if (!(nx < 0 ? rest : rest.slice(0, nx)).trim()) out = before.slice(0, h.index + (h[1] ? 1 : 0)) + rest.replace(/^\s*/, '');
        }
      }
    }
    return out.replace(/\n{3,}/g, '\n\n');
  }
  // Move a body image into the infobox: the main slot when it's empty, else image2. Keeps the body caption
  // (fallback: the given caption). Returns { text, slot, file } or null when the file isn't in the body.
  function moveBodyToInfobox(text, names, fallbackCaption = '', slot = null, layout = TAXO_LAYOUT) {
    const hit = findBodyFile(text, names);
    if (!hit) return null;
    if (!(layout.any ? findAnyInfobox(text) : findInfobox(text))) throw new Error('No infobox found.');
    if (!slot) {
      const cur = readSlots(text, layout);
      if (!cur.image) slot = 'image';
      else if (layout.slots.image2 && !cur.image2) slot = 'image2';
      else throw new Error(`“${hit.file}” is in the article body, but ${layout.slots.image2 ? 'both infobox image slots are' : 'the infobox image is'} in use.`);
    }
    const out = writeSlot(removeBodyFile(text, hit), slot, { file: hit.file, caption: hit.caption || fallbackCaption, orig: null, replaced: true }, layout);
    return { text: out, slot, file: hit.file, caption: hit.caption };
  }

  // WikiProject banner parameters asking for a photo, when set to yes. Returns { text, removed: [names] }.
  const TALK_FLAG_RE = /\|\s*(needs-photo|needs-image|needs-picture|image-needed|imageneeded|needs-photograph)\s*=\s*(yes|y|true|1)\s*(?=\||\}\})/gi;
  function clearPhotoFlags(text) {
    const removed = [];
    const out = text.replace(TALK_FLAG_RE, (m, name) => { removed.push(name); return ''; });
    return { text: out, removed };
  }

  // Insert [[File:…|thumb|caption]] on the line after the infobox.
  function addBelowInfobox(text, file, caption) {
    const ib = findInfobox(text);
    if (!ib) throw new Error('No infobox found to place the image below.');
    if (text.replace(/_/g, ' ').toLowerCase().includes(file.toLowerCase())) return text;
    const at = ib.t.end;
    const line = `[[File:${file}|thumb${caption ? '|' + caption : ''}]]`;
    return text.slice(0, at) + '\n' + line + (text[at] === '\n' ? '' : '\n') + text.slice(at);
  }

  // Returns { text, action: 'replace'|'add'|'caption'|'same', oldImage, template }
  // caption (optional): set image_caption (or caption) to this value, adding the parameter if missing.
  function setInfoboxImage(text, file, blankCaption, caption = '') {
    const ib = findInfobox(text);
    if (!ib) throw new Error('No taxobox (Speciesbox, Taxobox, Automatic taxobox …) found.');
    const { t, parts, template, params, img } = ib;
    const multiline = text.slice(t.start, t.end).includes('\n');
    const newParam = paramStyler(text, t, parts);

    const cap = params.find(p => p.name === 'image_caption') || params.find(p => p.name === 'caption');
    const oldImage = img ? stripComments(img.value).trim() : '';
    const sameImage = !!oldImage && normFile(oldImage) === normFile(file);
    const sameCaption = !caption || (!!cap && stripComments(cap.value).trim() === caption);
    if (sameImage && sameCaption) return { text, action: 'same', oldImage, template };
    const action = sameImage ? 'caption' : oldImage ? 'replace' : 'add';

    const edits = [];
    const capInsert = caption && !cap ? newParam('image_caption', caption) : '';
    if (img) {
      edits.push(setValue(img, sameImage ? img.value : file, capInsert));
    } else if (multiline) {
      const at = parts[0].start + text.slice(parts[0].start, parts[0].end).trimEnd().length;
      edits.push({ start: at, end: at, str: newParam('image', file) + capInsert });
    } else {
      edits.push({ start: parts[0].end, end: parts[0].end, str: newParam('image', file) + capInsert });
    }
    if (caption && cap) edits.push(setValue(cap, caption));
    if (blankCaption && action === 'replace') {
      params.filter(p => CAPTION_PARAMS.includes(p.name) && stripComments(p.value).trim() && !(caption && p === cap))
        .forEach(p => edits.push(setValue(p, '')));
    }

    return { text: applyEdits(text, edits), action, oldImage, template };
  }
  // PARSER END

  // ---------- Wikidata items by iNaturalist taxon ID (one SPARQL query per batch, cached) ----------
  const itemCache = new Map();   // taxon id → Promise<{ qid, enTitle, commonsCat } | null>
  function taxonItems(ids) {
    const todo = [...new Set(ids.filter(Boolean).map(String))].filter(id => !itemCache.has(id));
    for (let k = 0; k < todo.length; k += 150) {
      const chunk = todo.slice(k, k + 150);
      const q = `SELECT ?inat ?item ?article ?cat WHERE { VALUES ?inat { ${chunk.map(id => `"${id}"`).join(' ')} } ?item wdt:P3151 ?inat .`
        + ` OPTIONAL { ?article schema:about ?item ; schema:isPartOf <https://en.wikipedia.org/> . } OPTIONAL { ?item wdt:P373 ?cat . } }`;
      const p = request('GET', 'https://query.wikidata.org/sparql?format=json&query=' + encodeURIComponent(q), { headers: { Accept: 'application/sparql-results+json' } })
        .then(r => {
          const by = {};
          for (const b of r.results.bindings) {
            const id = b.inat.value, qid = b.item.value.split('/').pop();
            const e = ((by[id] ||= {})[qid] ||= { qid, enTitle: null, commonsCat: null });
            if (b.article) e.enTitle = decodeURIComponent(b.article.value.split('/wiki/')[1]).replace(/_/g, ' ');
            if (b.cat) e.commonsCat = b.cat.value;
          }
          return by;
        });
      for (const id of chunk) {
        // Exactly one item → use it; none or several → null (callers fall back to the name).
        itemCache.set(id, p.then(by => { const items = Object.values(by[id] || {}); return items.length === 1 ? items[0] : null; })
          .catch(e => { itemCache.delete(id); log('Wikidata lookup failed', e); return null; }));
      }
      capMap(itemCache, CACHE_CAP.item);
    }
    return Promise.all(ids.map(id => id ? itemCache.get(String(id)) : null));
  }
  const taxonItem = id => taxonItems([id]).then(r => r[0]);

  // ---------- enwiki article access ----------
  async function loadArticle(title) {
    const r = await en.get({
      action: 'query', prop: 'revisions|pageprops', rvprop: 'content|timestamp', rvslots: 'main', ppprop: 'wikibase_item',
      titles: title, redirects: 1, curtimestamp: 1,
    });
    const page = r.query.pages[0];
    if (page.missing || page.invalid) return { missing: true, title: page.title || title };
    const rev = page.revisions[0];
    return { title: page.title, text: rev.slots.main.content, baseTs: rev.timestamp, curTs: r.curtimestamp, qid: page.pageprops?.wikibase_item || null };
  }

  async function saveArticle(art, newText, summary, code) {
    const token = await en.token();
    const r = await en.post({
      action: 'edit', title: art.title, text: newText, summary, token, assert: 'user', _case: code || ibCode(summary),
      basetimestamp: art.baseTs, starttimestamp: art.curTs, nocreate: 1,
    });
    return r.edit;
  }

  // ---------- Commons upload (same file name / description as inat2wiki) ----------
  // iNaturalist returns some names HTML-escaped ("Jan Ebr &amp; Ivana Ebrová"): decode them. MediaWiki refuses titles
  // containing an HTML entity, and the author field should show the real name.
  const decodeEntities = s => { const t = document.createElement('textarea'); t.innerHTML = String(s ?? ''); return t.value; };
  // Characters MediaWiki doesn't allow in titles, plus anything that still looks like an entity ("&x;"), and the
  // invisible / control characters it strips or rejects.
  const sanitizeName = s => decodeEntities(s)
    .replace(/[#<>\[\]|{}:\/\\]/g, '-')
    .replace(/&(?=[a-z0-9#]+;)/gi, 'and ')
    .replace(/[\u0000-\u001f\u007f-\u009f\u00ad\u180e\u200b-\u200f\u2028-\u202e\u2060-\u2064\ufeff]/g, '')
    .replace(/~{3,}/g, '-')
    .replace(/_/g, ' ')      // an underscore is a space in a page name ("stli_ - …" would become "stli - …")
    .replace(/\s+/g, ' ').trim();
  const wikiSafe = s => String(s ?? '').replace(/\|/g, '&#124;').replace(/[\[\]{}]/g, '');

  function uploadInfo(obs, photo, description, commonsCat, { ext: extOverride, note, otherVersions } = {}) {
    const taxon = obs.taxon.name;
    const user = obs.user;
    const userName = decodeEntities(user.name || user.login_exact || user.login);
    const origUrl = photo.url.replace(/\/square\./, '/original.');
    // Keep the real file type: Commons rejects a name whose extension doesn't match the file (e.g. an animated GIF named .jpeg).
    const ext = extOverride || ((origUrl.match(/\.(png|gif)(\?|$)/i) || [])[1] || 'jpeg').toLowerCase();
    const filename = sanitizeName(`${taxon} - ${userName} - ${photo.id}`) + '.' + ext;
    const date = obs.observed_on || '';
    const desc = description || [taxon, obs.place_guess, date].filter(Boolean).join(', ') + ' (iNaturalist).';
    const coords = obs.geojson && !obs.obscured
      && (obs.geoprivacy == null || obs.geoprivacy === 'open')
      && (obs.taxon_geoprivacy == null || obs.taxon_geoprivacy === 'open')
      ? `{{Location|${obs.geojson.coordinates[1]}|${obs.geojson.coordinates[0]}|source:iNaturalist}}\n` : '';
    // Commons category from Wikidata (P373) if there is one; otherwise the taxon name, even if that category doesn't exist yet.
    const cats = [commonsCat || taxon, ...CONFIG.extraCategories].map(c => `[[Category:${c}]]`).join('\n');
    const text =
`=={{int:filedesc}}==
{{Information
|description=${description ? desc.replace(/\|/g, '&#124;') : wikiSafe(desc)}
|date=${date}
|source=https://www.inaturalist.org/photos/${photo.id}
|author=${user.id ? `[https://www.inaturalist.org/users/${user.id} ${wikiSafe(userName)}]` : wikiSafe(userName)}
|permission=
|other versions=${otherVersions ? `<gallery>\nFile:${otherVersions}\n</gallery>` : ''}
}}
${note ? note + '\n\n' : ''}${coords}
=={{int:license-header}}==
{{${LICENSES[photo.license_code]}}}

${obs.id ? `{{iNaturalist|${obs.id}}}\n` : ''}{{INaturalistreview}}

${cats}`;
    return { origUrl, filename, text };
  }

  // ---------- Commons structured data for a new upload ----------
  const LICENSE_Q = { 'cc-by': 'Q20007257', 'cc-by-sa': 'Q18199165', 'cc0': 'Q6938433' };
  const plainCaption = s => s.replace(/''+/g, '').replace(/\[\[(?:[^\]|]*\|)?([^\]]*)\]\]/g, '$1').replace(/\s+/g, ' ').trim().slice(0, 250);
  function sdcData(obs, photo, item, caption) {
    const ent = q => ({ value: { 'entity-type': 'item', 'numeric-id': +q.slice(1), id: q }, type: 'wikibase-entityid' });
    const str = v => ({ value: v, type: 'string' });
    const snak = (p, dv) => ({ snaktype: 'value', property: p, datavalue: dv });
    const stmt = (mainsnak, qualifiers) => ({ mainsnak, type: 'statement', rank: 'normal', ...(qualifiers ? { qualifiers } : {}) });
    const user = obs.user, userName = decodeEntities(user.name || user.login_exact || user.login);
    const claims = [
      stmt(snak('P275', ent(LICENSE_Q[photo.license_code]))),                                         // copyright license
      stmt(snak('P6216', ent(photo.license_code === 'cc0' ? 'Q88088423' : 'Q50423863'))),            // copyright status
      stmt(snak('P7482', ent('Q74228490')), {                                                         // source: file available on the internet
        P973: [snak('P973', str(`https://www.inaturalist.org/photos/${photo.id}`))],                  //   described at URL
        P137: [snak('P137', ent('Q16958215'))],                                                       //   operator: iNaturalist
      }),
      stmt({ snaktype: 'somevalue', property: 'P170' }, {                                             // creator (not a Wikidata item)
        P2093: [snak('P2093', str(userName))],
        ...(user.id ? { P2699: [snak('P2699', str(`https://www.inaturalist.org/users/${user.id}`))] } : {}),
      }),
    ];
    if (item?.qid) claims.unshift(stmt(snak('P180', ent(item.qid))));                                // depicts
    const data = { claims };
    const cap = caption ? plainCaption(caption) : '';
    if (cap) data.labels = { en: { language: 'en', value: cap } };                                   // file caption
    return data;
  }
  async function addStructuredData(file, obs, photo, item, caption) {
    const r = await commons.get({ action: 'query', prop: 'info', titles: 'File:' + file });
    const pageid = r.query.pages[0]?.pageid;
    if (!pageid) throw new Error('file page not found');
    const token = await commons.token();
    await commons.post({
      action: 'wbeditentity', id: 'M' + pageid, data: JSON.stringify(sdcData(obs, photo, item, caption)),
      token, assert: 'user', summary: `Structured data from iNaturalist photo ${photo.id}`, _case: 'C-SDC',
    });
  }

  // Commons files whose description page links to inaturalist.org/photos/<id> (any resolution, any uploader or tool).
  const photoRe = id => new RegExp(`inaturalist\\.org/photos/${id}(?!\\d)`);
  async function citesPhoto(titles, photoId) {
    const r = await commons.get({ action: 'query', prop: 'revisions', rvprop: 'content', rvslots: 'main', titles: titles.slice(0, 20).join('|') });
    const re = photoRe(photoId);
    const hit = (r.query.pages || []).find(pg => pg.revisions && re.test(pg.revisions[0].slots.main.content));
    return hit ? hit.title.replace(/^File:/, '') : null;
  }
  async function findBySource(photoId, typeRe = /\.(jpe?g|png|gif|tiff?|webp)$/i) {
    const r = await commons.get({ action: 'query', list: 'search', srnamespace: 6, srlimit: 10, srsearch: `insource:"inaturalist.org/photos/${photoId}"` });
    const titles = r.query.search.map(h => h.title).filter(t => typeRe.test(t));
    return titles.length ? citesPhoto(titles, photoId) : null;
  }

  // ---------- animated GIFs: playback length (MOS:ANIMATION) ----------
  const isGif = photo => /\.gif(\?|$)/i.test(photo.url);
  function gifDurationMs(buf) {
    const b = new Uint8Array(buf);
    let i = 13, total = 0, frames = 0;
    if (b[10] & 0x80) i += 3 * (1 << ((b[10] & 7) + 1));          // global colour table
    const skipSub = () => { while (i < b.length && b[i] !== 0) i += b[i] + 1; i++; };
    while (i < b.length) {
      const t = b[i++];
      if (t === 0x21) {                                             // extension
        if (b[i++] === 0xF9) { const d = b[i + 2] | (b[i + 3] << 8); total += (d < 2 ? 10 : d) * 10; frames++; }  // delays under 0.02 s play as 0.1 s
        skipSub();
      } else if (t === 0x2C) {                                      // image
        const flags = b[i + 8]; i += 9;
        if (flags & 0x80) i += 3 * (1 << ((flags & 7) + 1));
        i++; skipSub();
      } else break;
    }
    return { ms: total, frames };
  }
  const gifCache = new Map();   // photo id → Promise<{ ms, frames } | null>
  function gifInfo(photo) {
    if (!gifCache.has(photo.id)) {
      // Only the measurement is kept. The GIF bytes themselves were the single largest retained object
      // (several MB per photo, held for the life of the tab); uploadConvertedGif re-fetches them when it converts.
      gifCache.set(photo.id, request('GET', photo.url.replace(/\/square\./, '/original.'), { binary: true })
        .then(buf => gifDurationMs(buf)).catch(e => { log('GIF check failed', e); return null; }));
      capMap(gifCache, CACHE_CAP.gif);
    }
    return gifCache.get(photo.id);
  }

  // ---------- webm-muxer 5.1.4 (MIT License, Copyright (c) 2023 Vanilagy), embedded unchanged ----------
"use strict";
var WebMMuxer = (() => {
  var __defProp = Object.defineProperty;
  var __getOwnPropDesc = Object.getOwnPropertyDescriptor;
  var __getOwnPropNames = Object.getOwnPropertyNames;
  var __hasOwnProp = Object.prototype.hasOwnProperty;
  var __export = (target, all) => {
    for (var name in all)
      __defProp(target, name, { get: all[name], enumerable: true });
  };
  var __copyProps = (to, from, except, desc) => {
    if (from && typeof from === "object" || typeof from === "function") {
      for (let key of __getOwnPropNames(from))
        if (!__hasOwnProp.call(to, key) && key !== except)
          __defProp(to, key, { get: () => from[key], enumerable: !(desc = __getOwnPropDesc(from, key)) || desc.enumerable });
    }
    return to;
  };
  var __toCommonJS = (mod) => __copyProps(__defProp({}, "__esModule", { value: true }), mod);
  var __accessCheck = (obj, member, msg) => {
    if (!member.has(obj))
      throw TypeError("Cannot " + msg);
  };
  var __privateGet = (obj, member, getter) => {
    __accessCheck(obj, member, "read from private field");
    return getter ? getter.call(obj) : member.get(obj);
  };
  var __privateAdd = (obj, member, value) => {
    if (member.has(obj))
      throw TypeError("Cannot add the same private member more than once");
    member instanceof WeakSet ? member.add(obj) : member.set(obj, value);
  };
  var __privateSet = (obj, member, value, setter) => {
    __accessCheck(obj, member, "write to private field");
    setter ? setter.call(obj, value) : member.set(obj, value);
    return value;
  };
  var __privateMethod = (obj, member, method) => {
    __accessCheck(obj, member, "access private method");
    return method;
  };

  // src/index.ts
  var src_exports = {};
  __export(src_exports, {
    ArrayBufferTarget: () => ArrayBufferTarget,
    FileSystemWritableFileStreamTarget: () => FileSystemWritableFileStreamTarget,
    Muxer: () => Muxer,
    StreamTarget: () => StreamTarget,
    SubtitleEncoder: () => SubtitleEncoder
  });

  // src/ebml.ts
  var EBMLFloat32 = class {
    constructor(value) {
      this.value = value;
    }
  };
  var EBMLFloat64 = class {
    constructor(value) {
      this.value = value;
    }
  };
  var measureUnsignedInt = (value) => {
    if (value < 1 << 8) {
      return 1;
    } else if (value < 1 << 16) {
      return 2;
    } else if (value < 1 << 24) {
      return 3;
    } else if (value < 2 ** 32) {
      return 4;
    } else if (value < 2 ** 40) {
      return 5;
    } else {
      return 6;
    }
  };
  var measureEBMLVarInt = (value) => {
    if (value < (1 << 7) - 1) {
      return 1;
    } else if (value < (1 << 14) - 1) {
      return 2;
    } else if (value < (1 << 21) - 1) {
      return 3;
    } else if (value < (1 << 28) - 1) {
      return 4;
    } else if (value < 2 ** 35 - 1) {
      return 5;
    } else if (value < 2 ** 42 - 1) {
      return 6;
    } else {
      throw new Error("EBML VINT size not supported " + value);
    }
  };

  // src/misc.ts
  var readBits = (bytes, start, end) => {
    let result = 0;
    for (let i = start; i < end; i++) {
      let byteIndex = Math.floor(i / 8);
      let byte = bytes[byteIndex];
      let bitIndex = 7 - (i & 7);
      let bit = (byte & 1 << bitIndex) >> bitIndex;
      result <<= 1;
      result |= bit;
    }
    return result;
  };
  var writeBits = (bytes, start, end, value) => {
    for (let i = start; i < end; i++) {
      let byteIndex = Math.floor(i / 8);
      let byte = bytes[byteIndex];
      let bitIndex = 7 - (i & 7);
      byte &= ~(1 << bitIndex);
      byte |= (value & 1 << end - i - 1) >> end - i - 1 << bitIndex;
      bytes[byteIndex] = byte;
    }
  };

  // src/target.ts
  var isTarget = Symbol("isTarget");
  var Target = class {
  };
  isTarget;
  var ArrayBufferTarget = class extends Target {
    constructor() {
      super(...arguments);
      this.buffer = null;
    }
  };
  var StreamTarget = class extends Target {
    constructor(options) {
      super();
      this.options = options;
      if (typeof options !== "object") {
        throw new TypeError("StreamTarget requires an options object to be passed to its constructor.");
      }
      if (options.onData) {
        if (typeof options.onData !== "function") {
          throw new TypeError("options.onData, when provided, must be a function.");
        }
        if (options.onData.length < 2) {
          throw new TypeError(
            "options.onData, when provided, must be a function that takes in at least two arguments (data and position). Ignoring the position argument, which specifies the byte offset at which the data is to be written, can lead to broken outputs."
          );
        }
      }
      if (options.onHeader && typeof options.onHeader !== "function") {
        throw new TypeError("options.onHeader, when provided, must be a function.");
      }
      if (options.onCluster && typeof options.onCluster !== "function") {
        throw new TypeError("options.onCluster, when provided, must be a function.");
      }
      if (options.chunked !== void 0 && typeof options.chunked !== "boolean") {
        throw new TypeError("options.chunked, when provided, must be a boolean.");
      }
      if (options.chunkSize !== void 0 && (!Number.isInteger(options.chunkSize) || options.chunkSize < 1024)) {
        throw new TypeError("options.chunkSize, when provided, must be an integer and not smaller than 1024.");
      }
    }
  };
  var FileSystemWritableFileStreamTarget = class extends Target {
    constructor(stream, options) {
      super();
      this.stream = stream;
      this.options = options;
      if (!(stream instanceof FileSystemWritableFileStream)) {
        throw new TypeError("FileSystemWritableFileStreamTarget requires a FileSystemWritableFileStream instance.");
      }
      if (options !== void 0 && typeof options !== "object") {
        throw new TypeError("FileSystemWritableFileStreamTarget's options, when provided, must be an object.");
      }
      if (options) {
        if (options.chunkSize !== void 0 && (!Number.isInteger(options.chunkSize) || options.chunkSize <= 0)) {
          throw new TypeError("options.chunkSize, when provided, must be a positive integer");
        }
      }
    }
  };

  // src/writer.ts
  var _helper, _helperView, _writeByte, writeByte_fn, _writeFloat32, writeFloat32_fn, _writeFloat64, writeFloat64_fn, _writeUnsignedInt, writeUnsignedInt_fn, _writeString, writeString_fn;
  var Writer = class {
    constructor() {
      __privateAdd(this, _writeByte);
      __privateAdd(this, _writeFloat32);
      __privateAdd(this, _writeFloat64);
      __privateAdd(this, _writeUnsignedInt);
      __privateAdd(this, _writeString);
      this.pos = 0;
      __privateAdd(this, _helper, new Uint8Array(8));
      __privateAdd(this, _helperView, new DataView(__privateGet(this, _helper).buffer));
      this.offsets = /* @__PURE__ */ new WeakMap();
      this.dataOffsets = /* @__PURE__ */ new WeakMap();
    }
    seek(newPos) {
      this.pos = newPos;
    }
    writeEBMLVarInt(value, width = measureEBMLVarInt(value)) {
      let pos = 0;
      switch (width) {
        case 1:
          __privateGet(this, _helperView).setUint8(pos++, 1 << 7 | value);
          break;
        case 2:
          __privateGet(this, _helperView).setUint8(pos++, 1 << 6 | value >> 8);
          __privateGet(this, _helperView).setUint8(pos++, value);
          break;
        case 3:
          __privateGet(this, _helperView).setUint8(pos++, 1 << 5 | value >> 16);
          __privateGet(this, _helperView).setUint8(pos++, value >> 8);
          __privateGet(this, _helperView).setUint8(pos++, value);
          break;
        case 4:
          __privateGet(this, _helperView).setUint8(pos++, 1 << 4 | value >> 24);
          __privateGet(this, _helperView).setUint8(pos++, value >> 16);
          __privateGet(this, _helperView).setUint8(pos++, value >> 8);
          __privateGet(this, _helperView).setUint8(pos++, value);
          break;
        case 5:
          __privateGet(this, _helperView).setUint8(pos++, 1 << 3 | value / 2 ** 32 & 7);
          __privateGet(this, _helperView).setUint8(pos++, value >> 24);
          __privateGet(this, _helperView).setUint8(pos++, value >> 16);
          __privateGet(this, _helperView).setUint8(pos++, value >> 8);
          __privateGet(this, _helperView).setUint8(pos++, value);
          break;
        case 6:
          __privateGet(this, _helperView).setUint8(pos++, 1 << 2 | value / 2 ** 40 & 3);
          __privateGet(this, _helperView).setUint8(pos++, value / 2 ** 32 | 0);
          __privateGet(this, _helperView).setUint8(pos++, value >> 24);
          __privateGet(this, _helperView).setUint8(pos++, value >> 16);
          __privateGet(this, _helperView).setUint8(pos++, value >> 8);
          __privateGet(this, _helperView).setUint8(pos++, value);
          break;
        default:
          throw new Error("Bad EBML VINT size " + width);
      }
      this.write(__privateGet(this, _helper).subarray(0, pos));
    }
    writeEBML(data) {
      if (data === null)
        return;
      if (data instanceof Uint8Array) {
        this.write(data);
      } else if (Array.isArray(data)) {
        for (let elem of data) {
          this.writeEBML(elem);
        }
      } else {
        this.offsets.set(data, this.pos);
        __privateMethod(this, _writeUnsignedInt, writeUnsignedInt_fn).call(this, data.id);
        if (Array.isArray(data.data)) {
          let sizePos = this.pos;
          let sizeSize = data.size === -1 ? 1 : data.size ?? 4;
          if (data.size === -1) {
            __privateMethod(this, _writeByte, writeByte_fn).call(this, 255);
          } else {
            this.seek(this.pos + sizeSize);
          }
          let startPos = this.pos;
          this.dataOffsets.set(data, startPos);
          this.writeEBML(data.data);
          if (data.size !== -1) {
            let size = this.pos - startPos;
            let endPos = this.pos;
            this.seek(sizePos);
            this.writeEBMLVarInt(size, sizeSize);
            this.seek(endPos);
          }
        } else if (typeof data.data === "number") {
          let size = data.size ?? measureUnsignedInt(data.data);
          this.writeEBMLVarInt(size);
          __privateMethod(this, _writeUnsignedInt, writeUnsignedInt_fn).call(this, data.data, size);
        } else if (typeof data.data === "string") {
          this.writeEBMLVarInt(data.data.length);
          __privateMethod(this, _writeString, writeString_fn).call(this, data.data);
        } else if (data.data instanceof Uint8Array) {
          this.writeEBMLVarInt(data.data.byteLength, data.size);
          this.write(data.data);
        } else if (data.data instanceof EBMLFloat32) {
          this.writeEBMLVarInt(4);
          __privateMethod(this, _writeFloat32, writeFloat32_fn).call(this, data.data.value);
        } else if (data.data instanceof EBMLFloat64) {
          this.writeEBMLVarInt(8);
          __privateMethod(this, _writeFloat64, writeFloat64_fn).call(this, data.data.value);
        }
      }
    }
  };
  _helper = new WeakMap();
  _helperView = new WeakMap();
  _writeByte = new WeakSet();
  writeByte_fn = function(value) {
    __privateGet(this, _helperView).setUint8(0, value);
    this.write(__privateGet(this, _helper).subarray(0, 1));
  };
  _writeFloat32 = new WeakSet();
  writeFloat32_fn = function(value) {
    __privateGet(this, _helperView).setFloat32(0, value, false);
    this.write(__privateGet(this, _helper).subarray(0, 4));
  };
  _writeFloat64 = new WeakSet();
  writeFloat64_fn = function(value) {
    __privateGet(this, _helperView).setFloat64(0, value, false);
    this.write(__privateGet(this, _helper));
  };
  _writeUnsignedInt = new WeakSet();
  writeUnsignedInt_fn = function(value, width = measureUnsignedInt(value)) {
    let pos = 0;
    switch (width) {
      case 6:
        __privateGet(this, _helperView).setUint8(pos++, value / 2 ** 40 | 0);
      case 5:
        __privateGet(this, _helperView).setUint8(pos++, value / 2 ** 32 | 0);
      case 4:
        __privateGet(this, _helperView).setUint8(pos++, value >> 24);
      case 3:
        __privateGet(this, _helperView).setUint8(pos++, value >> 16);
      case 2:
        __privateGet(this, _helperView).setUint8(pos++, value >> 8);
      case 1:
        __privateGet(this, _helperView).setUint8(pos++, value);
        break;
      default:
        throw new Error("Bad UINT size " + width);
    }
    this.write(__privateGet(this, _helper).subarray(0, pos));
  };
  _writeString = new WeakSet();
  writeString_fn = function(str) {
    this.write(new Uint8Array(str.split("").map((x) => x.charCodeAt(0))));
  };
  var _target, _buffer, _bytes, _ensureSize, ensureSize_fn;
  var ArrayBufferTargetWriter = class extends Writer {
    constructor(target) {
      super();
      __privateAdd(this, _ensureSize);
      __privateAdd(this, _target, void 0);
      __privateAdd(this, _buffer, new ArrayBuffer(2 ** 16));
      __privateAdd(this, _bytes, new Uint8Array(__privateGet(this, _buffer)));
      __privateSet(this, _target, target);
    }
    write(data) {
      __privateMethod(this, _ensureSize, ensureSize_fn).call(this, this.pos + data.byteLength);
      __privateGet(this, _bytes).set(data, this.pos);
      this.pos += data.byteLength;
    }
    finalize() {
      __privateMethod(this, _ensureSize, ensureSize_fn).call(this, this.pos);
      __privateGet(this, _target).buffer = __privateGet(this, _buffer).slice(0, this.pos);
    }
  };
  _target = new WeakMap();
  _buffer = new WeakMap();
  _bytes = new WeakMap();
  _ensureSize = new WeakSet();
  ensureSize_fn = function(size) {
    let newLength = __privateGet(this, _buffer).byteLength;
    while (newLength < size)
      newLength *= 2;
    if (newLength === __privateGet(this, _buffer).byteLength)
      return;
    let newBuffer = new ArrayBuffer(newLength);
    let newBytes = new Uint8Array(newBuffer);
    newBytes.set(__privateGet(this, _bytes), 0);
    __privateSet(this, _buffer, newBuffer);
    __privateSet(this, _bytes, newBytes);
  };
  var _trackingWrites, _trackedWrites, _trackedStart, _trackedEnd;
  var BaseStreamTargetWriter = class extends Writer {
    constructor(target) {
      super();
      this.target = target;
      __privateAdd(this, _trackingWrites, false);
      __privateAdd(this, _trackedWrites, void 0);
      __privateAdd(this, _trackedStart, void 0);
      __privateAdd(this, _trackedEnd, void 0);
    }
    write(data) {
      if (!__privateGet(this, _trackingWrites))
        return;
      let pos = this.pos;
      if (pos < __privateGet(this, _trackedStart)) {
        if (pos + data.byteLength <= __privateGet(this, _trackedStart))
          return;
        data = data.subarray(__privateGet(this, _trackedStart) - pos);
        pos = 0;
      }
      let neededSize = pos + data.byteLength - __privateGet(this, _trackedStart);
      let newLength = __privateGet(this, _trackedWrites).byteLength;
      while (newLength < neededSize)
        newLength *= 2;
      if (newLength !== __privateGet(this, _trackedWrites).byteLength) {
        let copy = new Uint8Array(newLength);
        copy.set(__privateGet(this, _trackedWrites), 0);
        __privateSet(this, _trackedWrites, copy);
      }
      __privateGet(this, _trackedWrites).set(data, pos - __privateGet(this, _trackedStart));
      __privateSet(this, _trackedEnd, Math.max(__privateGet(this, _trackedEnd), pos + data.byteLength));
    }
    startTrackingWrites() {
      __privateSet(this, _trackingWrites, true);
      __privateSet(this, _trackedWrites, new Uint8Array(2 ** 10));
      __privateSet(this, _trackedStart, this.pos);
      __privateSet(this, _trackedEnd, this.pos);
    }
    getTrackedWrites() {
      if (!__privateGet(this, _trackingWrites)) {
        throw new Error("Can't get tracked writes since nothing was tracked.");
      }
      let slice = __privateGet(this, _trackedWrites).subarray(0, __privateGet(this, _trackedEnd) - __privateGet(this, _trackedStart));
      let result = {
        data: slice,
        start: __privateGet(this, _trackedStart),
        end: __privateGet(this, _trackedEnd)
      };
      __privateSet(this, _trackedWrites, void 0);
      __privateSet(this, _trackingWrites, false);
      return result;
    }
  };
  _trackingWrites = new WeakMap();
  _trackedWrites = new WeakMap();
  _trackedStart = new WeakMap();
  _trackedEnd = new WeakMap();
  var DEFAULT_CHUNK_SIZE = 2 ** 24;
  var MAX_CHUNKS_AT_ONCE = 2;
  var _sections, _lastFlushEnd, _ensureMonotonicity, _chunked, _chunkSize, _chunks, _writeDataIntoChunks, writeDataIntoChunks_fn, _insertSectionIntoChunk, insertSectionIntoChunk_fn, _createChunk, createChunk_fn, _flushChunks, flushChunks_fn;
  var StreamTargetWriter = class extends BaseStreamTargetWriter {
    constructor(target, ensureMonotonicity) {
      super(target);
      __privateAdd(this, _writeDataIntoChunks);
      __privateAdd(this, _insertSectionIntoChunk);
      __privateAdd(this, _createChunk);
      __privateAdd(this, _flushChunks);
      __privateAdd(this, _sections, []);
      __privateAdd(this, _lastFlushEnd, 0);
      __privateAdd(this, _ensureMonotonicity, void 0);
      __privateAdd(this, _chunked, void 0);
      __privateAdd(this, _chunkSize, void 0);
      __privateAdd(this, _chunks, []);
      __privateSet(this, _ensureMonotonicity, ensureMonotonicity);
      __privateSet(this, _chunked, target.options?.chunked ?? false);
      __privateSet(this, _chunkSize, target.options?.chunkSize ?? DEFAULT_CHUNK_SIZE);
    }
    write(data) {
      super.write(data);
      __privateGet(this, _sections).push({
        data: data.slice(),
        start: this.pos
      });
      this.pos += data.byteLength;
    }
    flush() {
      if (__privateGet(this, _sections).length === 0)
        return;
      let chunks = [];
      let sorted = [...__privateGet(this, _sections)].sort((a, b) => a.start - b.start);
      chunks.push({
        start: sorted[0].start,
        size: sorted[0].data.byteLength
      });
      for (let i = 1; i < sorted.length; i++) {
        let lastChunk = chunks[chunks.length - 1];
        let section = sorted[i];
        if (section.start <= lastChunk.start + lastChunk.size) {
          lastChunk.size = Math.max(lastChunk.size, section.start + section.data.byteLength - lastChunk.start);
        } else {
          chunks.push({
            start: section.start,
            size: section.data.byteLength
          });
        }
      }
      for (let chunk of chunks) {
        chunk.data = new Uint8Array(chunk.size);
        for (let section of __privateGet(this, _sections)) {
          if (chunk.start <= section.start && section.start < chunk.start + chunk.size) {
            chunk.data.set(section.data, section.start - chunk.start);
          }
        }
        if (__privateGet(this, _chunked)) {
          __privateMethod(this, _writeDataIntoChunks, writeDataIntoChunks_fn).call(this, chunk.data, chunk.start);
          __privateMethod(this, _flushChunks, flushChunks_fn).call(this);
        } else {
          if (__privateGet(this, _ensureMonotonicity) && chunk.start < __privateGet(this, _lastFlushEnd)) {
            throw new Error("Internal error: Monotonicity violation.");
          }
          this.target.options.onData?.(chunk.data, chunk.start);
          __privateSet(this, _lastFlushEnd, chunk.start + chunk.data.byteLength);
        }
      }
      __privateGet(this, _sections).length = 0;
    }
    finalize() {
      if (__privateGet(this, _chunked)) {
        __privateMethod(this, _flushChunks, flushChunks_fn).call(this, true);
      }
    }
  };
  _sections = new WeakMap();
  _lastFlushEnd = new WeakMap();
  _ensureMonotonicity = new WeakMap();
  _chunked = new WeakMap();
  _chunkSize = new WeakMap();
  _chunks = new WeakMap();
  _writeDataIntoChunks = new WeakSet();
  writeDataIntoChunks_fn = function(data, position) {
    let chunkIndex = __privateGet(this, _chunks).findIndex((x) => x.start <= position && position < x.start + __privateGet(this, _chunkSize));
    if (chunkIndex === -1)
      chunkIndex = __privateMethod(this, _createChunk, createChunk_fn).call(this, position);
    let chunk = __privateGet(this, _chunks)[chunkIndex];
    let relativePosition = position - chunk.start;
    let toWrite = data.subarray(0, Math.min(__privateGet(this, _chunkSize) - relativePosition, data.byteLength));
    chunk.data.set(toWrite, relativePosition);
    let section = {
      start: relativePosition,
      end: relativePosition + toWrite.byteLength
    };
    __privateMethod(this, _insertSectionIntoChunk, insertSectionIntoChunk_fn).call(this, chunk, section);
    if (chunk.written[0].start === 0 && chunk.written[0].end === __privateGet(this, _chunkSize)) {
      chunk.shouldFlush = true;
    }
    if (__privateGet(this, _chunks).length > MAX_CHUNKS_AT_ONCE) {
      for (let i = 0; i < __privateGet(this, _chunks).length - 1; i++) {
        __privateGet(this, _chunks)[i].shouldFlush = true;
      }
      __privateMethod(this, _flushChunks, flushChunks_fn).call(this);
    }
    if (toWrite.byteLength < data.byteLength) {
      __privateMethod(this, _writeDataIntoChunks, writeDataIntoChunks_fn).call(this, data.subarray(toWrite.byteLength), position + toWrite.byteLength);
    }
  };
  _insertSectionIntoChunk = new WeakSet();
  insertSectionIntoChunk_fn = function(chunk, section) {
    let low = 0;
    let high = chunk.written.length - 1;
    let index = -1;
    while (low <= high) {
      let mid = Math.floor(low + (high - low + 1) / 2);
      if (chunk.written[mid].start <= section.start) {
        low = mid + 1;
        index = mid;
      } else {
        high = mid - 1;
      }
    }
    chunk.written.splice(index + 1, 0, section);
    if (index === -1 || chunk.written[index].end < section.start)
      index++;
    while (index < chunk.written.length - 1 && chunk.written[index].end >= chunk.written[index + 1].start) {
      chunk.written[index].end = Math.max(chunk.written[index].end, chunk.written[index + 1].end);
      chunk.written.splice(index + 1, 1);
    }
  };
  _createChunk = new WeakSet();
  createChunk_fn = function(includesPosition) {
    let start = Math.floor(includesPosition / __privateGet(this, _chunkSize)) * __privateGet(this, _chunkSize);
    let chunk = {
      start,
      data: new Uint8Array(__privateGet(this, _chunkSize)),
      written: [],
      shouldFlush: false
    };
    __privateGet(this, _chunks).push(chunk);
    __privateGet(this, _chunks).sort((a, b) => a.start - b.start);
    return __privateGet(this, _chunks).indexOf(chunk);
  };
  _flushChunks = new WeakSet();
  flushChunks_fn = function(force = false) {
    for (let i = 0; i < __privateGet(this, _chunks).length; i++) {
      let chunk = __privateGet(this, _chunks)[i];
      if (!chunk.shouldFlush && !force)
        continue;
      for (let section of chunk.written) {
        if (__privateGet(this, _ensureMonotonicity) && chunk.start + section.start < __privateGet(this, _lastFlushEnd)) {
          throw new Error("Internal error: Monotonicity violation.");
        }
        this.target.options.onData?.(
          chunk.data.subarray(section.start, section.end),
          chunk.start + section.start
        );
        __privateSet(this, _lastFlushEnd, chunk.start + section.end);
      }
      __privateGet(this, _chunks).splice(i--, 1);
    }
  };
  var FileSystemWritableFileStreamTargetWriter = class extends StreamTargetWriter {
    constructor(target, ensureMonotonicity) {
      super(new StreamTarget({
        onData: (data, position) => target.stream.write({
          type: "write",
          data,
          position
        }),
        chunked: true,
        chunkSize: target.options?.chunkSize
      }), ensureMonotonicity);
    }
  };

  // src/muxer.ts
  var VIDEO_TRACK_NUMBER = 1;
  var AUDIO_TRACK_NUMBER = 2;
  var SUBTITLE_TRACK_NUMBER = 3;
  var VIDEO_TRACK_TYPE = 1;
  var AUDIO_TRACK_TYPE = 2;
  var SUBTITLE_TRACK_TYPE = 17;
  var MAX_CHUNK_LENGTH_MS = 2 ** 15;
  var CODEC_PRIVATE_MAX_SIZE = 2 ** 13;
  var APP_NAME = "https://github.com/Vanilagy/webm-muxer";
  var SEGMENT_SIZE_BYTES = 6;
  var CLUSTER_SIZE_BYTES = 5;
  var FIRST_TIMESTAMP_BEHAVIORS = ["strict", "offset", "permissive"];
  var _options, _writer, _segment, _segmentInfo, _seekHead, _tracksElement, _segmentDuration, _colourElement, _videoCodecPrivate, _audioCodecPrivate, _subtitleCodecPrivate, _cues, _currentCluster, _currentClusterTimestamp, _duration, _videoChunkQueue, _audioChunkQueue, _subtitleChunkQueue, _firstVideoTimestamp, _firstAudioTimestamp, _lastVideoTimestamp, _lastAudioTimestamp, _lastSubtitleTimestamp, _colorSpace, _finalized, _validateOptions, validateOptions_fn, _createFileHeader, createFileHeader_fn, _writeEBMLHeader, writeEBMLHeader_fn, _createCodecPrivatePlaceholders, createCodecPrivatePlaceholders_fn, _createColourElement, createColourElement_fn, _createSeekHead, createSeekHead_fn, _createSegmentInfo, createSegmentInfo_fn, _createTracks, createTracks_fn, _createSegment, createSegment_fn, _createCues, createCues_fn, _maybeFlushStreamingTargetWriter, maybeFlushStreamingTargetWriter_fn, _segmentDataOffset, segmentDataOffset_get, _writeVideoDecoderConfig, writeVideoDecoderConfig_fn, _fixVP9ColorSpace, fixVP9ColorSpace_fn, _writeSubtitleChunks, writeSubtitleChunks_fn, _createInternalChunk, createInternalChunk_fn, _validateTimestamp, validateTimestamp_fn, _writeBlock, writeBlock_fn, _createCodecPrivateElement, createCodecPrivateElement_fn, _writeCodecPrivate, writeCodecPrivate_fn, _createNewCluster, createNewCluster_fn, _finalizeCurrentCluster, finalizeCurrentCluster_fn, _ensureNotFinalized, ensureNotFinalized_fn;
  var Muxer = class {
    constructor(options) {
      __privateAdd(this, _validateOptions);
      __privateAdd(this, _createFileHeader);
      __privateAdd(this, _writeEBMLHeader);
      __privateAdd(this, _createCodecPrivatePlaceholders);
      __privateAdd(this, _createColourElement);
      __privateAdd(this, _createSeekHead);
      __privateAdd(this, _createSegmentInfo);
      __privateAdd(this, _createTracks);
      __privateAdd(this, _createSegment);
      __privateAdd(this, _createCues);
      __privateAdd(this, _maybeFlushStreamingTargetWriter);
      __privateAdd(this, _segmentDataOffset);
      __privateAdd(this, _writeVideoDecoderConfig);
      __privateAdd(this, _fixVP9ColorSpace);
      __privateAdd(this, _writeSubtitleChunks);
      __privateAdd(this, _createInternalChunk);
      __privateAdd(this, _validateTimestamp);
      __privateAdd(this, _writeBlock);
      __privateAdd(this, _createCodecPrivateElement);
      __privateAdd(this, _writeCodecPrivate);
      __privateAdd(this, _createNewCluster);
      __privateAdd(this, _finalizeCurrentCluster);
      __privateAdd(this, _ensureNotFinalized);
      __privateAdd(this, _options, void 0);
      __privateAdd(this, _writer, void 0);
      __privateAdd(this, _segment, void 0);
      __privateAdd(this, _segmentInfo, void 0);
      __privateAdd(this, _seekHead, void 0);
      __privateAdd(this, _tracksElement, void 0);
      __privateAdd(this, _segmentDuration, void 0);
      __privateAdd(this, _colourElement, void 0);
      __privateAdd(this, _videoCodecPrivate, void 0);
      __privateAdd(this, _audioCodecPrivate, void 0);
      __privateAdd(this, _subtitleCodecPrivate, void 0);
      __privateAdd(this, _cues, void 0);
      __privateAdd(this, _currentCluster, void 0);
      __privateAdd(this, _currentClusterTimestamp, void 0);
      __privateAdd(this, _duration, 0);
      __privateAdd(this, _videoChunkQueue, []);
      __privateAdd(this, _audioChunkQueue, []);
      __privateAdd(this, _subtitleChunkQueue, []);
      __privateAdd(this, _firstVideoTimestamp, void 0);
      __privateAdd(this, _firstAudioTimestamp, void 0);
      __privateAdd(this, _lastVideoTimestamp, -1);
      __privateAdd(this, _lastAudioTimestamp, -1);
      __privateAdd(this, _lastSubtitleTimestamp, -1);
      __privateAdd(this, _colorSpace, void 0);
      __privateAdd(this, _finalized, false);
      __privateMethod(this, _validateOptions, validateOptions_fn).call(this, options);
      __privateSet(this, _options, {
        type: "webm",
        firstTimestampBehavior: "strict",
        ...options
      });
      this.target = options.target;
      let ensureMonotonicity = !!__privateGet(this, _options).streaming;
      if (options.target instanceof ArrayBufferTarget) {
        __privateSet(this, _writer, new ArrayBufferTargetWriter(options.target));
      } else if (options.target instanceof StreamTarget) {
        __privateSet(this, _writer, new StreamTargetWriter(options.target, ensureMonotonicity));
      } else if (options.target instanceof FileSystemWritableFileStreamTarget) {
        __privateSet(this, _writer, new FileSystemWritableFileStreamTargetWriter(options.target, ensureMonotonicity));
      } else {
        throw new Error(`Invalid target: ${options.target}`);
      }
      __privateMethod(this, _createFileHeader, createFileHeader_fn).call(this);
    }
    addVideoChunk(chunk, meta, timestamp) {
      if (!(chunk instanceof EncodedVideoChunk)) {
        throw new TypeError("addVideoChunk's first argument (chunk) must be of type EncodedVideoChunk.");
      }
      if (meta && typeof meta !== "object") {
        throw new TypeError("addVideoChunk's second argument (meta), when provided, must be an object.");
      }
      if (timestamp !== void 0 && (!Number.isFinite(timestamp) || timestamp < 0)) {
        throw new TypeError(
          "addVideoChunk's third argument (timestamp), when provided, must be a non-negative real number."
        );
      }
      let data = new Uint8Array(chunk.byteLength);
      chunk.copyTo(data);
      this.addVideoChunkRaw(data, chunk.type, timestamp ?? chunk.timestamp, meta);
    }
    addVideoChunkRaw(data, type, timestamp, meta) {
      if (!(data instanceof Uint8Array)) {
        throw new TypeError("addVideoChunkRaw's first argument (data) must be an instance of Uint8Array.");
      }
      if (type !== "key" && type !== "delta") {
        throw new TypeError("addVideoChunkRaw's second argument (type) must be either 'key' or 'delta'.");
      }
      if (!Number.isFinite(timestamp) || timestamp < 0) {
        throw new TypeError("addVideoChunkRaw's third argument (timestamp) must be a non-negative real number.");
      }
      if (meta && typeof meta !== "object") {
        throw new TypeError("addVideoChunkRaw's fourth argument (meta), when provided, must be an object.");
      }
      __privateMethod(this, _ensureNotFinalized, ensureNotFinalized_fn).call(this);
      if (!__privateGet(this, _options).video)
        throw new Error("No video track declared.");
      if (__privateGet(this, _firstVideoTimestamp) === void 0)
        __privateSet(this, _firstVideoTimestamp, timestamp);
      if (meta)
        __privateMethod(this, _writeVideoDecoderConfig, writeVideoDecoderConfig_fn).call(this, meta);
      let videoChunk = __privateMethod(this, _createInternalChunk, createInternalChunk_fn).call(this, data, type, timestamp, VIDEO_TRACK_NUMBER);
      if (__privateGet(this, _options).video.codec === "V_VP9")
        __privateMethod(this, _fixVP9ColorSpace, fixVP9ColorSpace_fn).call(this, videoChunk);
      __privateSet(this, _lastVideoTimestamp, videoChunk.timestamp);
      while (__privateGet(this, _audioChunkQueue).length > 0 && __privateGet(this, _audioChunkQueue)[0].timestamp <= videoChunk.timestamp) {
        let audioChunk = __privateGet(this, _audioChunkQueue).shift();
        __privateMethod(this, _writeBlock, writeBlock_fn).call(this, audioChunk, false);
      }
      if (!__privateGet(this, _options).audio || videoChunk.timestamp <= __privateGet(this, _lastAudioTimestamp)) {
        __privateMethod(this, _writeBlock, writeBlock_fn).call(this, videoChunk, true);
      } else {
        __privateGet(this, _videoChunkQueue).push(videoChunk);
      }
      __privateMethod(this, _writeSubtitleChunks, writeSubtitleChunks_fn).call(this);
      __privateMethod(this, _maybeFlushStreamingTargetWriter, maybeFlushStreamingTargetWriter_fn).call(this);
    }
    addAudioChunk(chunk, meta, timestamp) {
      if (!(chunk instanceof EncodedAudioChunk)) {
        throw new TypeError("addAudioChunk's first argument (chunk) must be of type EncodedAudioChunk.");
      }
      if (meta && typeof meta !== "object") {
        throw new TypeError("addAudioChunk's second argument (meta), when provided, must be an object.");
      }
      if (timestamp !== void 0 && (!Number.isFinite(timestamp) || timestamp < 0)) {
        throw new TypeError(
          "addAudioChunk's third argument (timestamp), when provided, must be a non-negative real number."
        );
      }
      let data = new Uint8Array(chunk.byteLength);
      chunk.copyTo(data);
      this.addAudioChunkRaw(data, chunk.type, timestamp ?? chunk.timestamp, meta);
    }
    addAudioChunkRaw(data, type, timestamp, meta) {
      if (!(data instanceof Uint8Array)) {
        throw new TypeError("addAudioChunkRaw's first argument (data) must be an instance of Uint8Array.");
      }
      if (type !== "key" && type !== "delta") {
        throw new TypeError("addAudioChunkRaw's second argument (type) must be either 'key' or 'delta'.");
      }
      if (!Number.isFinite(timestamp) || timestamp < 0) {
        throw new TypeError("addAudioChunkRaw's third argument (timestamp) must be a non-negative real number.");
      }
      if (meta && typeof meta !== "object") {
        throw new TypeError("addAudioChunkRaw's fourth argument (meta), when provided, must be an object.");
      }
      __privateMethod(this, _ensureNotFinalized, ensureNotFinalized_fn).call(this);
      if (!__privateGet(this, _options).audio)
        throw new Error("No audio track declared.");
      if (__privateGet(this, _firstAudioTimestamp) === void 0)
        __privateSet(this, _firstAudioTimestamp, timestamp);
      if (meta?.decoderConfig) {
        if (__privateGet(this, _options).streaming) {
          __privateSet(this, _audioCodecPrivate, __privateMethod(this, _createCodecPrivateElement, createCodecPrivateElement_fn).call(this, meta.decoderConfig.description));
        } else {
          __privateMethod(this, _writeCodecPrivate, writeCodecPrivate_fn).call(this, __privateGet(this, _audioCodecPrivate), meta.decoderConfig.description);
        }
      }
      let audioChunk = __privateMethod(this, _createInternalChunk, createInternalChunk_fn).call(this, data, type, timestamp, AUDIO_TRACK_NUMBER);
      __privateSet(this, _lastAudioTimestamp, audioChunk.timestamp);
      while (__privateGet(this, _videoChunkQueue).length > 0 && __privateGet(this, _videoChunkQueue)[0].timestamp <= audioChunk.timestamp) {
        let videoChunk = __privateGet(this, _videoChunkQueue).shift();
        __privateMethod(this, _writeBlock, writeBlock_fn).call(this, videoChunk, true);
      }
      if (!__privateGet(this, _options).video || audioChunk.timestamp <= __privateGet(this, _lastVideoTimestamp)) {
        __privateMethod(this, _writeBlock, writeBlock_fn).call(this, audioChunk, !__privateGet(this, _options).video);
      } else {
        __privateGet(this, _audioChunkQueue).push(audioChunk);
      }
      __privateMethod(this, _writeSubtitleChunks, writeSubtitleChunks_fn).call(this);
      __privateMethod(this, _maybeFlushStreamingTargetWriter, maybeFlushStreamingTargetWriter_fn).call(this);
    }
    addSubtitleChunk(chunk, meta, timestamp) {
      if (typeof chunk !== "object" || !chunk) {
        throw new TypeError("addSubtitleChunk's first argument (chunk) must be an object.");
      } else {
        if (!(chunk.body instanceof Uint8Array)) {
          throw new TypeError("body must be an instance of Uint8Array.");
        }
        if (!Number.isFinite(chunk.timestamp) || chunk.timestamp < 0) {
          throw new TypeError("timestamp must be a non-negative real number.");
        }
        if (!Number.isFinite(chunk.duration) || chunk.duration < 0) {
          throw new TypeError("duration must be a non-negative real number.");
        }
        if (chunk.additions && !(chunk.additions instanceof Uint8Array)) {
          throw new TypeError("additions, when present, must be an instance of Uint8Array.");
        }
      }
      if (typeof meta !== "object") {
        throw new TypeError("addSubtitleChunk's second argument (meta) must be an object.");
      }
      __privateMethod(this, _ensureNotFinalized, ensureNotFinalized_fn).call(this);
      if (!__privateGet(this, _options).subtitles)
        throw new Error("No subtitle track declared.");
      if (meta?.decoderConfig) {
        if (__privateGet(this, _options).streaming) {
          __privateSet(this, _subtitleCodecPrivate, __privateMethod(this, _createCodecPrivateElement, createCodecPrivateElement_fn).call(this, meta.decoderConfig.description));
        } else {
          __privateMethod(this, _writeCodecPrivate, writeCodecPrivate_fn).call(this, __privateGet(this, _subtitleCodecPrivate), meta.decoderConfig.description);
        }
      }
      let subtitleChunk = __privateMethod(this, _createInternalChunk, createInternalChunk_fn).call(this, chunk.body, "key", timestamp ?? chunk.timestamp, SUBTITLE_TRACK_NUMBER, chunk.duration, chunk.additions);
      __privateSet(this, _lastSubtitleTimestamp, subtitleChunk.timestamp);
      __privateGet(this, _subtitleChunkQueue).push(subtitleChunk);
      __privateMethod(this, _writeSubtitleChunks, writeSubtitleChunks_fn).call(this);
      __privateMethod(this, _maybeFlushStreamingTargetWriter, maybeFlushStreamingTargetWriter_fn).call(this);
    }
    finalize() {
      if (__privateGet(this, _finalized)) {
        throw new Error("Cannot finalize a muxer more than once.");
      }
      while (__privateGet(this, _videoChunkQueue).length > 0)
        __privateMethod(this, _writeBlock, writeBlock_fn).call(this, __privateGet(this, _videoChunkQueue).shift(), true);
      while (__privateGet(this, _audioChunkQueue).length > 0)
        __privateMethod(this, _writeBlock, writeBlock_fn).call(this, __privateGet(this, _audioChunkQueue).shift(), true);
      while (__privateGet(this, _subtitleChunkQueue).length > 0 && __privateGet(this, _subtitleChunkQueue)[0].timestamp <= __privateGet(this, _duration)) {
        __privateMethod(this, _writeBlock, writeBlock_fn).call(this, __privateGet(this, _subtitleChunkQueue).shift(), false);
      }
      if (__privateGet(this, _currentCluster)) {
        __privateMethod(this, _finalizeCurrentCluster, finalizeCurrentCluster_fn).call(this);
      }
      __privateGet(this, _writer).writeEBML(__privateGet(this, _cues));
      if (!__privateGet(this, _options).streaming) {
        let endPos = __privateGet(this, _writer).pos;
        let segmentSize = __privateGet(this, _writer).pos - __privateGet(this, _segmentDataOffset, segmentDataOffset_get);
        __privateGet(this, _writer).seek(__privateGet(this, _writer).offsets.get(__privateGet(this, _segment)) + 4);
        __privateGet(this, _writer).writeEBMLVarInt(segmentSize, SEGMENT_SIZE_BYTES);
        __privateGet(this, _segmentDuration).data = new EBMLFloat64(__privateGet(this, _duration));
        __privateGet(this, _writer).seek(__privateGet(this, _writer).offsets.get(__privateGet(this, _segmentDuration)));
        __privateGet(this, _writer).writeEBML(__privateGet(this, _segmentDuration));
        __privateGet(this, _seekHead).data[0].data[1].data = __privateGet(this, _writer).offsets.get(__privateGet(this, _cues)) - __privateGet(this, _segmentDataOffset, segmentDataOffset_get);
        __privateGet(this, _seekHead).data[1].data[1].data = __privateGet(this, _writer).offsets.get(__privateGet(this, _segmentInfo)) - __privateGet(this, _segmentDataOffset, segmentDataOffset_get);
        __privateGet(this, _seekHead).data[2].data[1].data = __privateGet(this, _writer).offsets.get(__privateGet(this, _tracksElement)) - __privateGet(this, _segmentDataOffset, segmentDataOffset_get);
        __privateGet(this, _writer).seek(__privateGet(this, _writer).offsets.get(__privateGet(this, _seekHead)));
        __privateGet(this, _writer).writeEBML(__privateGet(this, _seekHead));
        __privateGet(this, _writer).seek(endPos);
      }
      __privateMethod(this, _maybeFlushStreamingTargetWriter, maybeFlushStreamingTargetWriter_fn).call(this);
      __privateGet(this, _writer).finalize();
      __privateSet(this, _finalized, true);
    }
  };
  _options = new WeakMap();
  _writer = new WeakMap();
  _segment = new WeakMap();
  _segmentInfo = new WeakMap();
  _seekHead = new WeakMap();
  _tracksElement = new WeakMap();
  _segmentDuration = new WeakMap();
  _colourElement = new WeakMap();
  _videoCodecPrivate = new WeakMap();
  _audioCodecPrivate = new WeakMap();
  _subtitleCodecPrivate = new WeakMap();
  _cues = new WeakMap();
  _currentCluster = new WeakMap();
  _currentClusterTimestamp = new WeakMap();
  _duration = new WeakMap();
  _videoChunkQueue = new WeakMap();
  _audioChunkQueue = new WeakMap();
  _subtitleChunkQueue = new WeakMap();
  _firstVideoTimestamp = new WeakMap();
  _firstAudioTimestamp = new WeakMap();
  _lastVideoTimestamp = new WeakMap();
  _lastAudioTimestamp = new WeakMap();
  _lastSubtitleTimestamp = new WeakMap();
  _colorSpace = new WeakMap();
  _finalized = new WeakMap();
  _validateOptions = new WeakSet();
  validateOptions_fn = function(options) {
    if (typeof options !== "object") {
      throw new TypeError("The muxer requires an options object to be passed to its constructor.");
    }
    if (!(options.target instanceof Target)) {
      throw new TypeError("The target must be provided and an instance of Target.");
    }
    if (options.video) {
      if (typeof options.video.codec !== "string") {
        throw new TypeError(`Invalid video codec: ${options.video.codec}. Must be a string.`);
      }
      if (!Number.isInteger(options.video.width) || options.video.width <= 0) {
        throw new TypeError(`Invalid video width: ${options.video.width}. Must be a positive integer.`);
      }
      if (!Number.isInteger(options.video.height) || options.video.height <= 0) {
        throw new TypeError(`Invalid video height: ${options.video.height}. Must be a positive integer.`);
      }
      if (options.video.frameRate !== void 0) {
        if (!Number.isFinite(options.video.frameRate) || options.video.frameRate <= 0) {
          throw new TypeError(
            `Invalid video frame rate: ${options.video.frameRate}. Must be a positive number.`
          );
        }
      }
      if (options.video.alpha !== void 0 && typeof options.video.alpha !== "boolean") {
        throw new TypeError(`Invalid video alpha: ${options.video.alpha}. Must be a boolean.`);
      }
    }
    if (options.audio) {
      if (typeof options.audio.codec !== "string") {
        throw new TypeError(`Invalid audio codec: ${options.audio.codec}. Must be a string.`);
      }
      if (!Number.isInteger(options.audio.numberOfChannels) || options.audio.numberOfChannels <= 0) {
        throw new TypeError(
          `Invalid number of audio channels: ${options.audio.numberOfChannels}. Must be a positive integer.`
        );
      }
      if (!Number.isInteger(options.audio.sampleRate) || options.audio.sampleRate <= 0) {
        throw new TypeError(
          `Invalid audio sample rate: ${options.audio.sampleRate}. Must be a positive integer.`
        );
      }
      if (options.audio.bitDepth !== void 0) {
        if (!Number.isInteger(options.audio.bitDepth) || options.audio.bitDepth <= 0) {
          throw new TypeError(
            `Invalid audio bit depth: ${options.audio.bitDepth}. Must be a positive integer.`
          );
        }
      }
    }
    if (options.subtitles) {
      if (typeof options.subtitles.codec !== "string") {
        throw new TypeError(`Invalid subtitles codec: ${options.subtitles.codec}. Must be a string.`);
      }
    }
    if (options.type !== void 0 && !["webm", "matroska"].includes(options.type)) {
      throw new TypeError(`Invalid type: ${options.type}. Must be 'webm' or 'matroska'.`);
    }
    if (options.firstTimestampBehavior && !FIRST_TIMESTAMP_BEHAVIORS.includes(options.firstTimestampBehavior)) {
      throw new TypeError(`Invalid first timestamp behavior: ${options.firstTimestampBehavior}`);
    }
    if (options.streaming !== void 0 && typeof options.streaming !== "boolean") {
      throw new TypeError(`Invalid streaming option: ${options.streaming}. Must be a boolean.`);
    }
  };
  _createFileHeader = new WeakSet();
  createFileHeader_fn = function() {
    if (__privateGet(this, _writer) instanceof BaseStreamTargetWriter && __privateGet(this, _writer).target.options.onHeader) {
      __privateGet(this, _writer).startTrackingWrites();
    }
    __privateMethod(this, _writeEBMLHeader, writeEBMLHeader_fn).call(this);
    if (!__privateGet(this, _options).streaming) {
      __privateMethod(this, _createSeekHead, createSeekHead_fn).call(this);
    }
    __privateMethod(this, _createSegmentInfo, createSegmentInfo_fn).call(this);
    __privateMethod(this, _createCodecPrivatePlaceholders, createCodecPrivatePlaceholders_fn).call(this);
    __privateMethod(this, _createColourElement, createColourElement_fn).call(this);
    if (!__privateGet(this, _options).streaming) {
      __privateMethod(this, _createTracks, createTracks_fn).call(this);
      __privateMethod(this, _createSegment, createSegment_fn).call(this);
    } else {
    }
    __privateMethod(this, _createCues, createCues_fn).call(this);
    __privateMethod(this, _maybeFlushStreamingTargetWriter, maybeFlushStreamingTargetWriter_fn).call(this);
  };
  _writeEBMLHeader = new WeakSet();
  writeEBMLHeader_fn = function() {
    let ebmlHeader = { id: 440786851 /* EBML */, data: [
      { id: 17030 /* EBMLVersion */, data: 1 },
      { id: 17143 /* EBMLReadVersion */, data: 1 },
      { id: 17138 /* EBMLMaxIDLength */, data: 4 },
      { id: 17139 /* EBMLMaxSizeLength */, data: 8 },
      { id: 17026 /* DocType */, data: __privateGet(this, _options).type ?? "webm" },
      { id: 17031 /* DocTypeVersion */, data: 2 },
      { id: 17029 /* DocTypeReadVersion */, data: 2 }
    ] };
    __privateGet(this, _writer).writeEBML(ebmlHeader);
  };
  _createCodecPrivatePlaceholders = new WeakSet();
  createCodecPrivatePlaceholders_fn = function() {
    __privateSet(this, _videoCodecPrivate, { id: 236 /* Void */, size: 4, data: new Uint8Array(CODEC_PRIVATE_MAX_SIZE) });
    __privateSet(this, _audioCodecPrivate, { id: 236 /* Void */, size: 4, data: new Uint8Array(CODEC_PRIVATE_MAX_SIZE) });
    __privateSet(this, _subtitleCodecPrivate, { id: 236 /* Void */, size: 4, data: new Uint8Array(CODEC_PRIVATE_MAX_SIZE) });
  };
  _createColourElement = new WeakSet();
  createColourElement_fn = function() {
    __privateSet(this, _colourElement, { id: 21936 /* Colour */, data: [
      { id: 21937 /* MatrixCoefficients */, data: 2 },
      { id: 21946 /* TransferCharacteristics */, data: 2 },
      { id: 21947 /* Primaries */, data: 2 },
      { id: 21945 /* Range */, data: 0 }
    ] });
  };
  _createSeekHead = new WeakSet();
  createSeekHead_fn = function() {
    const kaxCues = new Uint8Array([28, 83, 187, 107]);
    const kaxInfo = new Uint8Array([21, 73, 169, 102]);
    const kaxTracks = new Uint8Array([22, 84, 174, 107]);
    let seekHead = { id: 290298740 /* SeekHead */, data: [
      { id: 19899 /* Seek */, data: [
        { id: 21419 /* SeekID */, data: kaxCues },
        { id: 21420 /* SeekPosition */, size: 5, data: 0 }
      ] },
      { id: 19899 /* Seek */, data: [
        { id: 21419 /* SeekID */, data: kaxInfo },
        { id: 21420 /* SeekPosition */, size: 5, data: 0 }
      ] },
      { id: 19899 /* Seek */, data: [
        { id: 21419 /* SeekID */, data: kaxTracks },
        { id: 21420 /* SeekPosition */, size: 5, data: 0 }
      ] }
    ] };
    __privateSet(this, _seekHead, seekHead);
  };
  _createSegmentInfo = new WeakSet();
  createSegmentInfo_fn = function() {
    let segmentDuration = { id: 17545 /* Duration */, data: new EBMLFloat64(0) };
    __privateSet(this, _segmentDuration, segmentDuration);
    let segmentInfo = { id: 357149030 /* Info */, data: [
      { id: 2807729 /* TimestampScale */, data: 1e6 },
      { id: 19840 /* MuxingApp */, data: APP_NAME },
      { id: 22337 /* WritingApp */, data: APP_NAME },
      !__privateGet(this, _options).streaming ? segmentDuration : null
    ] };
    __privateSet(this, _segmentInfo, segmentInfo);
  };
  _createTracks = new WeakSet();
  createTracks_fn = function() {
    let tracksElement = { id: 374648427 /* Tracks */, data: [] };
    __privateSet(this, _tracksElement, tracksElement);
    if (__privateGet(this, _options).video) {
      tracksElement.data.push({ id: 174 /* TrackEntry */, data: [
        { id: 215 /* TrackNumber */, data: VIDEO_TRACK_NUMBER },
        { id: 29637 /* TrackUID */, data: VIDEO_TRACK_NUMBER },
        { id: 131 /* TrackType */, data: VIDEO_TRACK_TYPE },
        { id: 134 /* CodecID */, data: __privateGet(this, _options).video.codec },
        __privateGet(this, _videoCodecPrivate),
        __privateGet(this, _options).video.frameRate ? { id: 2352003 /* DefaultDuration */, data: 1e9 / __privateGet(this, _options).video.frameRate } : null,
        { id: 224 /* Video */, data: [
          { id: 176 /* PixelWidth */, data: __privateGet(this, _options).video.width },
          { id: 186 /* PixelHeight */, data: __privateGet(this, _options).video.height },
          __privateGet(this, _options).video.alpha ? { id: 21440 /* AlphaMode */, data: 1 } : null,
          __privateGet(this, _colourElement)
        ] }
      ] });
    }
    if (__privateGet(this, _options).audio) {
      __privateSet(this, _audioCodecPrivate, __privateGet(this, _options).streaming ? __privateGet(this, _audioCodecPrivate) || null : { id: 236 /* Void */, size: 4, data: new Uint8Array(CODEC_PRIVATE_MAX_SIZE) });
      tracksElement.data.push({ id: 174 /* TrackEntry */, data: [
        { id: 215 /* TrackNumber */, data: AUDIO_TRACK_NUMBER },
        { id: 29637 /* TrackUID */, data: AUDIO_TRACK_NUMBER },
        { id: 131 /* TrackType */, data: AUDIO_TRACK_TYPE },
        { id: 134 /* CodecID */, data: __privateGet(this, _options).audio.codec },
        __privateGet(this, _audioCodecPrivate),
        { id: 225 /* Audio */, data: [
          { id: 181 /* SamplingFrequency */, data: new EBMLFloat32(__privateGet(this, _options).audio.sampleRate) },
          { id: 159 /* Channels */, data: __privateGet(this, _options).audio.numberOfChannels },
          __privateGet(this, _options).audio.bitDepth ? { id: 25188 /* BitDepth */, data: __privateGet(this, _options).audio.bitDepth } : null
        ] }
      ] });
    }
    if (__privateGet(this, _options).subtitles) {
      tracksElement.data.push({ id: 174 /* TrackEntry */, data: [
        { id: 215 /* TrackNumber */, data: SUBTITLE_TRACK_NUMBER },
        { id: 29637 /* TrackUID */, data: SUBTITLE_TRACK_NUMBER },
        { id: 131 /* TrackType */, data: SUBTITLE_TRACK_TYPE },
        { id: 134 /* CodecID */, data: __privateGet(this, _options).subtitles.codec },
        __privateGet(this, _subtitleCodecPrivate)
      ] });
    }
  };
  _createSegment = new WeakSet();
  createSegment_fn = function() {
    let segment = {
      id: 408125543 /* Segment */,
      size: __privateGet(this, _options).streaming ? -1 : SEGMENT_SIZE_BYTES,
      data: [
        !__privateGet(this, _options).streaming ? __privateGet(this, _seekHead) : null,
        __privateGet(this, _segmentInfo),
        __privateGet(this, _tracksElement)
      ]
    };
    __privateSet(this, _segment, segment);
    __privateGet(this, _writer).writeEBML(segment);
    if (__privateGet(this, _writer) instanceof BaseStreamTargetWriter && __privateGet(this, _writer).target.options.onHeader) {
      let { data, start } = __privateGet(this, _writer).getTrackedWrites();
      __privateGet(this, _writer).target.options.onHeader(data, start);
    }
  };
  _createCues = new WeakSet();
  createCues_fn = function() {
    __privateSet(this, _cues, { id: 475249515 /* Cues */, data: [] });
  };
  _maybeFlushStreamingTargetWriter = new WeakSet();
  maybeFlushStreamingTargetWriter_fn = function() {
    if (__privateGet(this, _writer) instanceof StreamTargetWriter) {
      __privateGet(this, _writer).flush();
    }
  };
  _segmentDataOffset = new WeakSet();
  segmentDataOffset_get = function() {
    return __privateGet(this, _writer).dataOffsets.get(__privateGet(this, _segment));
  };
  _writeVideoDecoderConfig = new WeakSet();
  writeVideoDecoderConfig_fn = function(meta) {
    if (!meta.decoderConfig)
      return;
    if (meta.decoderConfig.colorSpace) {
      let colorSpace = meta.decoderConfig.colorSpace;
      __privateSet(this, _colorSpace, colorSpace);
      __privateGet(this, _colourElement).data = [
        { id: 21937 /* MatrixCoefficients */, data: {
          "rgb": 1,
          "bt709": 1,
          "bt470bg": 5,
          "smpte170m": 6
        }[colorSpace.matrix] },
        { id: 21946 /* TransferCharacteristics */, data: {
          "bt709": 1,
          "smpte170m": 6,
          "iec61966-2-1": 13
        }[colorSpace.transfer] },
        { id: 21947 /* Primaries */, data: {
          "bt709": 1,
          "bt470bg": 5,
          "smpte170m": 6
        }[colorSpace.primaries] },
        { id: 21945 /* Range */, data: [1, 2][Number(colorSpace.fullRange)] }
      ];
      if (!__privateGet(this, _options).streaming) {
        let endPos = __privateGet(this, _writer).pos;
        __privateGet(this, _writer).seek(__privateGet(this, _writer).offsets.get(__privateGet(this, _colourElement)));
        __privateGet(this, _writer).writeEBML(__privateGet(this, _colourElement));
        __privateGet(this, _writer).seek(endPos);
      }
    }
    if (meta.decoderConfig.description) {
      if (__privateGet(this, _options).streaming) {
        __privateSet(this, _videoCodecPrivate, __privateMethod(this, _createCodecPrivateElement, createCodecPrivateElement_fn).call(this, meta.decoderConfig.description));
      } else {
        __privateMethod(this, _writeCodecPrivate, writeCodecPrivate_fn).call(this, __privateGet(this, _videoCodecPrivate), meta.decoderConfig.description);
      }
    }
  };
  _fixVP9ColorSpace = new WeakSet();
  fixVP9ColorSpace_fn = function(chunk) {
    if (chunk.type !== "key")
      return;
    if (!__privateGet(this, _colorSpace))
      return;
    let i = 0;
    if (readBits(chunk.data, 0, 2) !== 2)
      return;
    i += 2;
    let profile = (readBits(chunk.data, i + 1, i + 2) << 1) + readBits(chunk.data, i + 0, i + 1);
    i += 2;
    if (profile === 3)
      i++;
    let showExistingFrame = readBits(chunk.data, i + 0, i + 1);
    i++;
    if (showExistingFrame)
      return;
    let frameType = readBits(chunk.data, i + 0, i + 1);
    i++;
    if (frameType !== 0)
      return;
    i += 2;
    let syncCode = readBits(chunk.data, i + 0, i + 24);
    i += 24;
    if (syncCode !== 4817730)
      return;
    if (profile >= 2)
      i++;
    let colorSpaceID = {
      "rgb": 7,
      "bt709": 2,
      "bt470bg": 1,
      "smpte170m": 3
    }[__privateGet(this, _colorSpace).matrix];
    writeBits(chunk.data, i + 0, i + 3, colorSpaceID);
  };
  _writeSubtitleChunks = new WeakSet();
  writeSubtitleChunks_fn = function() {
    let lastWrittenMediaTimestamp = Math.min(
      __privateGet(this, _options).video ? __privateGet(this, _lastVideoTimestamp) : Infinity,
      __privateGet(this, _options).audio ? __privateGet(this, _lastAudioTimestamp) : Infinity
    );
    let queue = __privateGet(this, _subtitleChunkQueue);
    while (queue.length > 0 && queue[0].timestamp <= lastWrittenMediaTimestamp) {
      __privateMethod(this, _writeBlock, writeBlock_fn).call(this, queue.shift(), !__privateGet(this, _options).video && !__privateGet(this, _options).audio);
    }
  };
  _createInternalChunk = new WeakSet();
  createInternalChunk_fn = function(data, type, timestamp, trackNumber, duration, additions) {
    let adjustedTimestamp = __privateMethod(this, _validateTimestamp, validateTimestamp_fn).call(this, timestamp, trackNumber);
    let internalChunk = {
      data,
      additions,
      type,
      timestamp: adjustedTimestamp,
      duration,
      trackNumber
    };
    return internalChunk;
  };
  _validateTimestamp = new WeakSet();
  validateTimestamp_fn = function(timestamp, trackNumber) {
    let lastTimestamp = trackNumber === VIDEO_TRACK_NUMBER ? __privateGet(this, _lastVideoTimestamp) : trackNumber === AUDIO_TRACK_NUMBER ? __privateGet(this, _lastAudioTimestamp) : __privateGet(this, _lastSubtitleTimestamp);
    if (trackNumber !== SUBTITLE_TRACK_NUMBER) {
      let firstTimestamp = trackNumber === VIDEO_TRACK_NUMBER ? __privateGet(this, _firstVideoTimestamp) : __privateGet(this, _firstAudioTimestamp);
      if (__privateGet(this, _options).firstTimestampBehavior === "strict" && lastTimestamp === -1 && timestamp !== 0) {
        throw new Error(
          `The first chunk for your media track must have a timestamp of 0 (received ${timestamp}). Non-zero first timestamps are often caused by directly piping frames or audio data from a MediaStreamTrack into the encoder. Their timestamps are typically relative to the age of the document, which is probably what you want.

If you want to offset all timestamps of a track such that the first one is zero, set firstTimestampBehavior: 'offset' in the options.
If you want to allow non-zero first timestamps, set firstTimestampBehavior: 'permissive'.
`
        );
      } else if (__privateGet(this, _options).firstTimestampBehavior === "offset") {
        timestamp -= firstTimestamp;
      }
    }
    if (timestamp < lastTimestamp) {
      throw new Error(
        `Timestamps must be monotonically increasing (went from ${lastTimestamp} to ${timestamp}).`
      );
    }
    if (timestamp < 0) {
      throw new Error(`Timestamps must be non-negative (received ${timestamp}).`);
    }
    return timestamp;
  };
  _writeBlock = new WeakSet();
  writeBlock_fn = function(chunk, canCreateNewCluster) {
    if (__privateGet(this, _options).streaming && !__privateGet(this, _tracksElement)) {
      __privateMethod(this, _createTracks, createTracks_fn).call(this);
      __privateMethod(this, _createSegment, createSegment_fn).call(this);
    }
    let msTimestamp = Math.floor(chunk.timestamp / 1e3);
    let relativeTimestamp = msTimestamp - __privateGet(this, _currentClusterTimestamp);
    let shouldCreateNewClusterFromKeyFrame = canCreateNewCluster && chunk.type === "key" && relativeTimestamp >= 1e3;
    let clusterWouldBeTooLong = relativeTimestamp >= MAX_CHUNK_LENGTH_MS;
    if (!__privateGet(this, _currentCluster) || shouldCreateNewClusterFromKeyFrame || clusterWouldBeTooLong) {
      __privateMethod(this, _createNewCluster, createNewCluster_fn).call(this, msTimestamp);
      relativeTimestamp = 0;
    }
    if (relativeTimestamp < 0) {
      return;
    }
    let prelude = new Uint8Array(4);
    let view = new DataView(prelude.buffer);
    view.setUint8(0, 128 | chunk.trackNumber);
    view.setInt16(1, relativeTimestamp, false);
    if (chunk.duration === void 0 && !chunk.additions) {
      view.setUint8(3, Number(chunk.type === "key") << 7);
      let simpleBlock = { id: 163 /* SimpleBlock */, data: [
        prelude,
        chunk.data
      ] };
      __privateGet(this, _writer).writeEBML(simpleBlock);
    } else {
      let msDuration = Math.floor(chunk.duration / 1e3);
      let blockGroup = { id: 160 /* BlockGroup */, data: [
        { id: 161 /* Block */, data: [
          prelude,
          chunk.data
        ] },
        chunk.duration !== void 0 ? { id: 155 /* BlockDuration */, data: msDuration } : null,
        chunk.additions ? { id: 30113 /* BlockAdditions */, data: chunk.additions } : null
      ] };
      __privateGet(this, _writer).writeEBML(blockGroup);
    }
    __privateSet(this, _duration, Math.max(__privateGet(this, _duration), msTimestamp));
  };
  _createCodecPrivateElement = new WeakSet();
  createCodecPrivateElement_fn = function(data) {
    return { id: 25506 /* CodecPrivate */, size: 4, data: new Uint8Array(data) };
  };
  _writeCodecPrivate = new WeakSet();
  writeCodecPrivate_fn = function(element, data) {
    let endPos = __privateGet(this, _writer).pos;
    __privateGet(this, _writer).seek(__privateGet(this, _writer).offsets.get(element));
    let codecPrivateElementSize = 2 + 4 + data.byteLength;
    let voidDataSize = CODEC_PRIVATE_MAX_SIZE - codecPrivateElementSize;
    if (voidDataSize < 0) {
      let newByteLength = data.byteLength + voidDataSize;
      if (data instanceof ArrayBuffer) {
        data = data.slice(0, newByteLength);
      } else {
        data = data.buffer.slice(0, newByteLength);
      }
      voidDataSize = 0;
    }
    element = [
      __privateMethod(this, _createCodecPrivateElement, createCodecPrivateElement_fn).call(this, data),
      { id: 236 /* Void */, size: 4, data: new Uint8Array(voidDataSize) }
    ];
    __privateGet(this, _writer).writeEBML(element);
    __privateGet(this, _writer).seek(endPos);
  };
  _createNewCluster = new WeakSet();
  createNewCluster_fn = function(timestamp) {
    if (__privateGet(this, _currentCluster)) {
      __privateMethod(this, _finalizeCurrentCluster, finalizeCurrentCluster_fn).call(this);
    }
    if (__privateGet(this, _writer) instanceof BaseStreamTargetWriter && __privateGet(this, _writer).target.options.onCluster) {
      __privateGet(this, _writer).startTrackingWrites();
    }
    __privateSet(this, _currentCluster, {
      id: 524531317 /* Cluster */,
      size: __privateGet(this, _options).streaming ? -1 : CLUSTER_SIZE_BYTES,
      data: [
        { id: 231 /* Timestamp */, data: timestamp }
      ]
    });
    __privateGet(this, _writer).writeEBML(__privateGet(this, _currentCluster));
    __privateSet(this, _currentClusterTimestamp, timestamp);
    let clusterOffsetFromSegment = __privateGet(this, _writer).offsets.get(__privateGet(this, _currentCluster)) - __privateGet(this, _segmentDataOffset, segmentDataOffset_get);
    __privateGet(this, _cues).data.push({ id: 187 /* CuePoint */, data: [
      { id: 179 /* CueTime */, data: timestamp },
      __privateGet(this, _options).video ? { id: 183 /* CueTrackPositions */, data: [
        { id: 247 /* CueTrack */, data: VIDEO_TRACK_NUMBER },
        { id: 241 /* CueClusterPosition */, data: clusterOffsetFromSegment }
      ] } : null,
      __privateGet(this, _options).audio ? { id: 183 /* CueTrackPositions */, data: [
        { id: 247 /* CueTrack */, data: AUDIO_TRACK_NUMBER },
        { id: 241 /* CueClusterPosition */, data: clusterOffsetFromSegment }
      ] } : null
    ] });
  };
  _finalizeCurrentCluster = new WeakSet();
  finalizeCurrentCluster_fn = function() {
    if (!__privateGet(this, _options).streaming) {
      let clusterSize = __privateGet(this, _writer).pos - __privateGet(this, _writer).dataOffsets.get(__privateGet(this, _currentCluster));
      let endPos = __privateGet(this, _writer).pos;
      __privateGet(this, _writer).seek(__privateGet(this, _writer).offsets.get(__privateGet(this, _currentCluster)) + 4);
      __privateGet(this, _writer).writeEBMLVarInt(clusterSize, CLUSTER_SIZE_BYTES);
      __privateGet(this, _writer).seek(endPos);
    }
    if (__privateGet(this, _writer) instanceof BaseStreamTargetWriter && __privateGet(this, _writer).target.options.onCluster) {
      let { data, start } = __privateGet(this, _writer).getTrackedWrites();
      __privateGet(this, _writer).target.options.onCluster(data, start, __privateGet(this, _currentClusterTimestamp));
    }
  };
  _ensureNotFinalized = new WeakSet();
  ensureNotFinalized_fn = function() {
    if (__privateGet(this, _finalized)) {
      throw new Error("Cannot add new video or audio chunks after the file has been finalized.");
    }
  };

  // src/subtitles.ts
  var cueBlockHeaderRegex = /(?:(.+?)\n)?((?:\d{2}:)?\d{2}:\d{2}.\d{3})\s+-->\s+((?:\d{2}:)?\d{2}:\d{2}.\d{3})/g;
  var preambleStartRegex = /^WEBVTT.*?\n{2}/;
  var timestampRegex = /(?:(\d{2}):)?(\d{2}):(\d{2}).(\d{3})/;
  var inlineTimestampRegex = /<(?:(\d{2}):)?(\d{2}):(\d{2}).(\d{3})>/g;
  var textEncoder = new TextEncoder();
  var _options2, _config, _preambleSeen, _preambleBytes, _preambleEmitted, _parseTimestamp, parseTimestamp_fn, _formatTimestamp, formatTimestamp_fn;
  var SubtitleEncoder = class {
    constructor(options) {
      __privateAdd(this, _parseTimestamp);
      __privateAdd(this, _formatTimestamp);
      __privateAdd(this, _options2, void 0);
      __privateAdd(this, _config, void 0);
      __privateAdd(this, _preambleSeen, false);
      __privateAdd(this, _preambleBytes, void 0);
      __privateAdd(this, _preambleEmitted, false);
      __privateSet(this, _options2, options);
    }
    configure(config) {
      if (config.codec !== "webvtt") {
        throw new Error("Codec must be 'webvtt'.");
      }
      __privateSet(this, _config, config);
    }
    encode(text) {
      if (!__privateGet(this, _config)) {
        throw new Error("Encoder not configured.");
      }
      text = text.replace("\r\n", "\n").replace("\r", "\n");
      cueBlockHeaderRegex.lastIndex = 0;
      let match;
      if (!__privateGet(this, _preambleSeen)) {
        if (!preambleStartRegex.test(text)) {
          let error = new Error("WebVTT preamble incorrect.");
          __privateGet(this, _options2).error(error);
          throw error;
        }
        match = cueBlockHeaderRegex.exec(text);
        let preamble = text.slice(0, match?.index ?? text.length).trimEnd();
        if (!preamble) {
          let error = new Error("No WebVTT preamble provided.");
          __privateGet(this, _options2).error(error);
          throw error;
        }
        __privateSet(this, _preambleBytes, textEncoder.encode(preamble));
        __privateSet(this, _preambleSeen, true);
        if (match) {
          text = text.slice(match.index);
          cueBlockHeaderRegex.lastIndex = 0;
        }
      }
      while (match = cueBlockHeaderRegex.exec(text)) {
        let notes = text.slice(0, match.index);
        let cueIdentifier = match[1] || "";
        let matchEnd = match.index + match[0].length;
        let bodyStart = text.indexOf("\n", matchEnd) + 1;
        let cueSettings = text.slice(matchEnd, bodyStart).trim();
        let bodyEnd = text.indexOf("\n\n", matchEnd);
        if (bodyEnd === -1)
          bodyEnd = text.length;
        let startTime = __privateMethod(this, _parseTimestamp, parseTimestamp_fn).call(this, match[2]);
        let endTime = __privateMethod(this, _parseTimestamp, parseTimestamp_fn).call(this, match[3]);
        let duration = endTime - startTime;
        let body = text.slice(bodyStart, bodyEnd);
        let additions = `${cueSettings}
${cueIdentifier}
${notes}`;
        inlineTimestampRegex.lastIndex = 0;
        body = body.replace(inlineTimestampRegex, (match2) => {
          let time = __privateMethod(this, _parseTimestamp, parseTimestamp_fn).call(this, match2.slice(1, -1));
          let offsetTime = time - startTime;
          return `<${__privateMethod(this, _formatTimestamp, formatTimestamp_fn).call(this, offsetTime)}>`;
        });
        text = text.slice(bodyEnd).trimStart();
        cueBlockHeaderRegex.lastIndex = 0;
        let chunk = {
          body: textEncoder.encode(body),
          additions: additions.trim() === "" ? void 0 : textEncoder.encode(additions),
          timestamp: startTime * 1e3,
          duration: duration * 1e3
        };
        let meta = {};
        if (!__privateGet(this, _preambleEmitted)) {
          meta.decoderConfig = {
            description: __privateGet(this, _preambleBytes)
          };
          __privateSet(this, _preambleEmitted, true);
        }
        __privateGet(this, _options2).output(chunk, meta);
      }
    }
  };
  _options2 = new WeakMap();
  _config = new WeakMap();
  _preambleSeen = new WeakMap();
  _preambleBytes = new WeakMap();
  _preambleEmitted = new WeakMap();
  _parseTimestamp = new WeakSet();
  parseTimestamp_fn = function(string) {
    let match = timestampRegex.exec(string);
    if (!match)
      throw new Error("Expected match.");
    return 60 * 60 * 1e3 * Number(match[1] || "0") + 60 * 1e3 * Number(match[2]) + 1e3 * Number(match[3]) + Number(match[4]);
  };
  _formatTimestamp = new WeakSet();
  formatTimestamp_fn = function(timestamp) {
    let hours = Math.floor(timestamp / (60 * 60 * 1e3));
    let minutes = Math.floor(timestamp % (60 * 60 * 1e3) / (60 * 1e3));
    let seconds = Math.floor(timestamp % (60 * 1e3) / 1e3);
    let milliseconds = timestamp % 1e3;
    return hours.toString().padStart(2, "0") + ":" + minutes.toString().padStart(2, "0") + ":" + seconds.toString().padStart(2, "0") + "." + milliseconds.toString().padStart(3, "0");
  };
  return __toCommonJS(src_exports);
})();
if (typeof module === "object" && typeof module.exports === "object") Object.assign(module.exports, WebMMuxer)

  // ---------- animated GIF → WebM video (WebCodecs: ImageDecoder + VideoEncoder, muxed by webm-muxer) ----------
  const canConvertVideo = () => typeof ImageDecoder !== 'undefined' && typeof VideoEncoder !== 'undefined'
    && typeof VideoFrame !== 'undefined' && typeof OffscreenCanvas !== 'undefined';

  // Highest quality first: VP9 at quantizer 0 (the finest step), then VP9/VP8 at a very high bitrate.
  async function pickVideoCodec(width, height) {
    const bitrate = Math.min(80e6, Math.max(8e6, width * height * 120));
    const tries = [
      [{ codec: 'vp09.00.41.08', bitrateMode: 'quantizer' }, 'V_VP9', { vp9: { quantizer: 0 } }],
      [{ codec: 'vp09.00.51.08', bitrateMode: 'quantizer' }, 'V_VP9', { vp9: { quantizer: 0 } }],
      [{ codec: 'vp09.00.41.08', bitrate }, 'V_VP9', {}],
      [{ codec: 'vp09.00.51.08', bitrate }, 'V_VP9', {}],
      [{ codec: 'vp8', bitrate }, 'V_VP8', {}],
    ];
    for (const [c, muxCodec, frameOpts] of tries) {
      const config = { ...c, width, height, framerate: 30, latencyMode: 'quality' };
      try { if ((await VideoEncoder.isConfigSupported(config)).supported) return { config, muxCodec, frameOpts }; } catch (e) {}
    }
    throw new Error('this browser cannot encode VP9 or VP8 video');
  }

  // Returns { blob, width, height, ms, frames }. Frame timings are kept exactly; transparent areas become white.
  async function gifToWebm(buf, status = () => {}) {
    if (!canConvertVideo()) throw new Error('this browser lacks WebCodecs (Firefox 133 or later is needed to convert GIFs)');
    // ImageDecoder, VideoEncoder and VideoFrame each hold native memory that the JS garbage collector does
    // not release promptly, so every one of them is closed in the finally block below. Without it, a
    // conversion that threw part-way -- a frame that fails to decode, an encoder error, a rejected flush --
    // left the decoder and the encoder open for the life of the tab, holding the decoded GIF track and the
    // encoder's queued frames. Repeated failed conversions were enough to exhaust the system commit limit.
    let dec = null, enc = null, first = null, frame = null;
    const shut = o => { try { o && o.close(); } catch (e) {} };
    try {
      dec = new ImageDecoder({ data: buf, type: 'image/gif' });
      await dec.tracks.ready;
      await dec.completed;
      const n = dec.tracks.selectedTrack.frameCount;
      first = (await dec.decode({ frameIndex: 0 })).image;
      // VP8/VP9 4:2:0 needs even dimensions: pad by one pixel where needed.
      const w = first.displayWidth + (first.displayWidth % 2), h = first.displayHeight + (first.displayHeight % 2);
      const { config, muxCodec, frameOpts } = await pickVideoCodec(w, h);
      const canvas = new OffscreenCanvas(w, h);
      const ctx = canvas.getContext('2d');
      const target = new WebMMuxer.ArrayBufferTarget();
      const muxer = new WebMMuxer.Muxer({ target, video: { codec: muxCodec, width: w, height: h }, firstTimestampBehavior: 'offset' });
      let failure = null;
      enc = new VideoEncoder({ output: (chunk, meta) => muxer.addVideoChunk(chunk, meta), error: e => { failure = e; } });
      enc.configure(config);
      let t = 0;   // microseconds
      const push = (timestamp, duration, keyFrame) => {
        const vf = new VideoFrame(canvas, { timestamp, duration });
        // encode() throws if the encoder has already failed; the frame is released either way.
        try { enc.encode(vf, { keyFrame, ...frameOpts }); } finally { vf.close(); }
      };
      for (let k = 0; k < n; k++) {
        frame = k === 0 ? first : (await dec.decode({ frameIndex: k })).image;
        first = null;   // ownership of the first frame passes to `frame`
        const dur = frame.duration >= 20000 ? frame.duration : 100000;   // delays under 0.02 s play as 0.1 s, as in browsers
        try {
          ctx.fillStyle = '#fff';
          ctx.fillRect(0, 0, w, h);
          ctx.drawImage(frame, 0, 0);
        } finally {
          shut(frame);
          frame = null;
        }
        push(t, dur, k % 60 === 0);
        t += dur;
        if (failure) throw failure;
        if (k % 8 === 0) status(`Converting GIF to video… frame ${k + 1} of ${n}`);
        if (enc.encodeQueueSize > 8) await new Promise(r => setTimeout(r, 0));
      }
      push(t, 1000, false);   // repeat the last frame at the end so it stays on screen for its full delay
      await enc.flush();
      if (failure) throw failure;
      muxer.finalize();
      return { buffer: target.buffer, width: w, height: h, ms: t / 1000, frames: n, codec: config.codec, mode: config.bitrateMode === 'quantizer' ? 'quantizer 0' : `${Math.round(config.bitrate / 1e6)} Mbit/s` };
    } finally {
      // Runs on success and on every failure path. close() on an already-closed object throws, hence shut().
      shut(frame);
      shut(first);
      shut(enc);
      shut(dec);
    }
  }

  // ---------- animated GIF → lossless WebM (VP9 lossless, RGB) with ffmpeg compiled to WebAssembly, in a worker ----------
  // The encoder (~32 MB) is downloaded from jsDelivr on first use, checked against these SHA-256 hashes, and cached.
  const FFMPEG = {
    base: 'https://cdn.jsdelivr.net/npm/@ffmpeg/core@0.12.10/dist/umd/',
    js: ['ffmpeg-core.js', 'smarW5UlVYgd1jEGY5hplKGCrLK3/yXPEKJfejesKyE='],
    wasm: ['ffmpeg-core.wasm', 'n1eUelvVMNjwDFs/LLKjSS+qfl2CMxU0LWqGVtCmt7c='],
    // -lossless 1 with planar RGB (gbrp): every pixel of every frame is kept exactly; frame timings are kept.
    args: ['-i', 'in.gif', '-c:v', 'libvpx-vp9', '-lossless', '1', '-pix_fmt', 'gbrp', '-cpu-used', '5', '-an', '-f', 'webm', 'out.webm'],
  };
  const b64sha256 = async buf => btoa(String.fromCharCode(...new Uint8Array(await crypto.subtle.digest('SHA-256', buf))));
  async function fetchVerified([name, hash], lib = FFMPEG) {
    const url = lib.base + name;
    let cache = null;
    try { cache = await caches.open(lib.cache || 'inat-infobox-ffmpeg-0.12.10'); } catch (e) {}
    try {
      const hit = cache && await cache.match(url);
      if (hit) { const buf = await hit.arrayBuffer(); if (await b64sha256(buf) === hash) return buf; }
    } catch (e) {}
    const buf = await request('GET', url, { binary: true });
    if (await b64sha256(buf) !== hash) throw new Error(`downloaded ${name} failed its integrity check`);
    try { if (cache) await cache.put(url, new Response(buf.slice(0))); } catch (e) {}
    return buf;
  }
  let ffmpegFiles = null;
  function loadFfmpeg(status) {
    ffmpegFiles ||= (async () => {
      status('Getting the video encoder (about 32 MB the first time, cached afterwards)…');
      const [js, wasm] = await Promise.all([fetchVerified(FFMPEG.js), fetchVerified(FFMPEG.wasm)]);
      return { js: new TextDecoder().decode(js), wasm };
    })().catch(e => { ffmpegFiles = null; throw e; });
    return ffmpegFiles;
  }

  // Runs inside the worker (serialised with toString, after the ffmpeg-core script).
  function ffmpegWorkerMain() {
    self.onmessage = async ({ data }) => {
      try {
        const core = await createFFmpegCore({ wasmBinary: data.wasm });
        const log = [];
        core.setLogger(d => { log.push(d.message); if (log.length > 30) log.shift(); });
        core.setProgress(p => self.postMessage({ type: 'progress', progress: p.progress }));
        core.FS.writeFile('in.gif', new Uint8Array(data.gif));
        core.setTimeout(-1);
        core.exec(...data.args);
        if (core.ret !== 0) throw new Error(`ffmpeg exited with ${core.ret}: ${log.slice(-4).join(' | ')}`);
        const out = core.FS.readFile('out.webm');
        self.postMessage({ type: 'done', out: out.buffer }, [out.buffer]);
      } catch (e) {
        self.postMessage({ type: 'error', message: String((e && e.message) || e) });
      }
    };
  }

  // A conversion still running when the page is hidden holds the encoder's wasm heap for as long as the page
  // sits in the back/forward cache. A real navigation destroys the document and its workers with it, so this
  // covers the bfcache case rather than ordinary navigation.
  const liveEncoders = new Set();
  window.addEventListener('pagehide', () => {
    for (const w of liveEncoders) { try { w.terminate(); } catch (e) {} }
    liveEncoders.clear();
  });

  // gifBuf is transferred (detached) to the worker. Resolves to the WebM as an ArrayBuffer.
  async function gifToLosslessWebm(gifBuf, status = () => {}) {
    const files = await loadFfmpeg(status);
    status('Converting GIF to lossless video…');
    return new Promise((resolve, reject) => {
      let worker, url;
      const fail = msg => { try { worker && worker.terminate(); } catch (e) {} liveEncoders.delete(worker); if (url) URL.revokeObjectURL(url); ffmpegFiles = null; reject(new Error(msg)); };
      try {
        url = URL.createObjectURL(new Blob([files.js, `\n;(${ffmpegWorkerMain.toString()})();`], { type: 'text/javascript' }));
        worker = new Worker(url);
        liveEncoders.add(worker);
      } catch (e) {
        return fail(`this page does not allow the video encoder to run (${e.message || e})`);
      }
      const watchdog = setTimeout(() => fail('the video encoder did not finish within 10 minutes'), 600000);
      worker.onerror = e => { if (e.preventDefault) e.preventDefault(); clearTimeout(watchdog); fail(`the video encoder could not run (${e.message || 'blocked by the page'})`); };
      worker.onmessage = ({ data }) => {
        if (data.type === 'progress') status(`Converting GIF to lossless video… ${Math.max(0, Math.min(100, Math.round(data.progress * 100)))}%`);
        // The ~32 MB wasm binary and the core script are released after each conversion; fetchVerified
        // serves them from the Cache Storage copy next time, so this costs a re-read, not a re-download.
        else if (data.type === 'done') { clearTimeout(watchdog); worker.terminate(); liveEncoders.delete(worker); URL.revokeObjectURL(url); ffmpegFiles = null; resolve(data.out); }
        else if (data.type === 'error') { clearTimeout(watchdog); fail(`conversion failed: ${data.message}`); }
      };
      const wasm = files.wasm.slice(0);   // keep the cached copy; the worker gets its own
      worker.postMessage({ wasm, gif: gifBuf, args: FFMPEG.args }, [wasm, gifBuf]);
    });
  }

  const canConvertGifs = () => CONFIG.convertLongGifs && ((typeof Worker !== 'undefined' && typeof WebAssembly !== 'undefined') || (CONFIG.lossyFallback && canConvertVideo()));
  const LOSSY_NOTE = gifFile => `This video was converted from the original animated GIF ([[:File:${gifFile}]]) because English Wikipedia's accessibility guideline asks for animations longer than five seconds to be provided as video with playback controls ([[:en:Wikipedia:Manual of Style/Accessibility#Animations|MOS:ANIMATION]]). The conversion is lossy (VP9 at the highest quality the uploader's browser offered); the GIF is the exact original.`;
  async function uploadWebm(filename, text, buffer, comment) {
    const token = await commons.token();
    const form = new FormData();
    for (const [k, v] of Object.entries(tagged({ action: 'upload', filename, text, comment, token, assert: 'user', format: 'json', formatversion: 2, _case: 'C-UPLOAD' }))) form.append(k, v);
    form.append('file', new Blob([buffer], { type: 'video/webm' }), filename);
    return checkApi(await request('POST', API.commons, { form })).upload;
  }
  const CONVERSION_NOTE = "This video was converted losslessly (VP9 lossless, RGB) from the original animated GIF on iNaturalist, because English Wikipedia's accessibility guideline asks for animations longer than five seconds to be provided as video with playback controls ([[:en:Wikipedia:Manual of Style/Accessibility#Animations|MOS:ANIMATION]]).";

  // Long GIF → lossless WebM on Commons. Nothing is uploaded if conversion fails. Returns { file, uploaded, video: true }.
  async function uploadConvertedGif(obs, photo, status, description, commonsCat) {
    status('Checking Commons for an earlier video of this photo…');
    try {
      const prev = await findBySource(photo.id, /\.(webm|ogv)$/i);
      if (prev) return { file: prev, uploaded: false, video: true };
    } catch (e) {
      log('source check skipped:', e);
    }
    const gifBytes = await request('GET', photo.url.replace(/\/square\./, '/original.'), { binary: true });
    let webm = null, losslessError = null;
    if (typeof Worker !== 'undefined' && typeof WebAssembly !== 'undefined') {
      try { webm = await gifToLosslessWebm(gifBytes.slice(0), status); }
      catch (e) { losslessError = e.message || String(e); log('lossless conversion unavailable:', e); }
    } else {
      losslessError = 'this browser has no WebAssembly workers';
    }
    if (!webm) {
      if (!CONFIG.lossyFallback || !canConvertVideo()) throw new Error(`Lossless conversion failed (${losslessError}) and no fallback encoder is available. Nothing was uploaded.`);
      return uploadLossyPair(obs, photo, status, description, commonsCat, gifBytes, losslessError);
    }
    const { filename, text } = uploadInfo(obs, photo, description, commonsCat, { ext: 'webm', note: CONVERSION_NOTE });
    status(`Uploading ${(webm.byteLength / 1048576).toFixed(1)} MB video to Commons…`);
    const u = await uploadWebm(filename, text, webm, CONFIG.commonsSummary(obs.id) + ' (animated GIF converted losslessly to WebM)');
    if (u.result === 'Success') { fileHow.set(howKey(u.filename), 'NEW'); return { file: u.filename.replace(/_/g, ' '), uploaded: true, video: true, method: 'lossless' }; }
    if (u.warnings?.duplicate) return { file: [].concat(u.warnings.duplicate)[0].replace(/_/g, ' '), uploaded: false, video: true };
    if (u.warnings?.exists) {
      if (await citesPhoto(['File:' + filename], photo.id)) return { file: filename, uploaded: false, video: true };
      throw new Error(`A different file named “${filename}” already exists on Commons.`);
    }
    throw new Error('Commons upload stopped: ' + JSON.stringify(u.warnings || u));
  }

  // Fallback: the GIF itself, then a highest-quality lossy WebM; each lists the other under "other versions".
  async function uploadLossyPair(obs, photo, status, description, commonsCat, gifBytes, losslessError) {
    status(`Lossless encoder blocked (${losslessError}). Using the high-quality fallback…`);
    const gifName = uploadInfo(obs, photo, description, commonsCat).filename;
    const webmName = uploadInfo(obs, photo, description, commonsCat, { ext: 'webm' }).filename;
    const gif = await uploadToCommons(obs, photo, t => status('Original GIF: ' + t), description, commonsCat, { otherVersions: webmName });
    status('Converting GIF to high-quality video…');
    const v = await gifToWebm(gifBytes.slice(0), status);
    const { text } = uploadInfo(obs, photo, description, commonsCat, { ext: 'webm', note: LOSSY_NOTE(gif.file), otherVersions: gif.file });
    status(`Uploading ${(v.buffer.byteLength / 1048576).toFixed(1)} MB video to Commons…`);
    const u = await uploadWebm(webmName, text, v.buffer, CONFIG.commonsSummary(obs.id) + ' (animated GIF converted to WebM, lossy; original GIF uploaded alongside)');
    let file;
    if (u.result === 'Success') file = u.filename.replace(/_/g, ' ');
    else if (u.warnings?.duplicate) file = [].concat(u.warnings.duplicate)[0].replace(/_/g, ' ');
    else if (u.warnings?.exists && await citesPhoto(['File:' + webmName], photo.id)) file = webmName;
    else throw new Error((u.warnings?.exists ? `A different file named “${webmName}” already exists on Commons.` : 'Commons upload stopped: ' + JSON.stringify(u.warnings || u)) + ` (The GIF was uploaded as ${gif.file}.)`);
    return { file, uploaded: u.result === 'Success', video: true, method: 'lossy', losslessError, gifFile: gif.file, gifUploaded: gif.uploaded, encoder: `${v.codec}, ${v.mode}` };
  }

  async function sha1Hex(buf) {
    const h = await crypto.subtle.digest('SHA-1', buf);
    return [...new Uint8Array(h)].map(b => b.toString(16).padStart(2, '0')).join('');
  }

  // Returns { file, uploaded: bool }
  async function uploadToCommons(obs, photo, status, description, commonsCat, infoOpts) {
    let { origUrl, filename, text } = uploadInfo(obs, photo, description, commonsCat, infoOpts);
    status('Checking Commons for an existing copy…');
    try {
      const buf = await request('GET', origUrl, { binary: true });
      const r = await commons.get({ action: 'query', list: 'allimages', aisha1: await sha1Hex(buf), ailimit: 10 });
      const hits = r.query.allimages.map(x => x.title.replace(/^File:/, ''));   // identical copies under other names
      if (hits.length) return { file: hits[0], uploaded: false, alts: hits.slice(1) };
    } catch (e) {
      log('duplicate check skipped:', e);
    }
    status('Checking Commons for an upload of this iNaturalist photo…');
    try {
      const prev = await findBySource(photo.id);
      if (prev) return { file: prev, uploaded: false };
    } catch (e) {
      log('source check skipped:', e);
    }
    status('Checking Commons for the same picture by this observer…');
    const same = await findSameOnCommons(obs, photo);
    if (same) {
      if (!same.upgrade) return { file: same.file, uploaded: false, sameAs: true };
      status(`Uploading a higher-resolution version over ${same.file}…`);
      const tk = await commons.token();
      const d = photo.original_dimensions;
      const up = await commons.post({ action: 'upload', filename: same.file, url: origUrl, ignorewarnings: 1, token: tk, assert: 'user',
        comment: `Higher-resolution version of the same picture (${d.width}×${d.height}, was ${same.width}×${same.height}) from https://www.inaturalist.org/observations/${obs.id} per [[COM:OW]]`, _case: 'C-OVERWRITE' });
      if (up.upload?.result !== 'Success') throw new Error('Commons new version stopped: ' + JSON.stringify(up.upload?.warnings || up.upload || up));
      fileHow.set(howKey(same.file), 'UPGRADED');
      return { file: same.file, uploaded: false, upgraded: true };
    }
    status('Uploading to Commons…');
    const token = await commons.token();
    const post = name => commons.post({ action: 'upload', filename: name, url: origUrl, text, comment: CONFIG.commonsSummary(obs.id), token, assert: 'user', _case: 'C-UPLOAD' });
    let u = (await post(filename)).upload;
    // badfilename: Commons changed the name (a character it doesn't allow in file names) and says what it would
    // use instead; upload again under that name.
    if (u.result !== 'Success' && u.warnings?.badfilename && Object.keys(u.warnings).length === 1) {
      filename = String(u.warnings.badfilename).replace(/_/g, ' ');
      u = (await post(filename)).upload;
    }
    if (u.result === 'Success') { fileHow.set(howKey(u.filename), 'NEW'); return { file: u.filename.replace(/_/g, ' '), uploaded: true }; }
    if (u.warnings?.duplicate) return { file: [].concat(u.warnings.duplicate)[0].replace(/_/g, ' '), uploaded: false };
    if (u.warnings?.exists) {
      // Same name taken: reuse it if its description page cites this same iNaturalist photo.
      if (await citesPhoto(['File:' + filename], photo.id)) return { file: filename, uploaded: false };
      throw new Error(`A different file named “${filename}” already exists on Commons.`);
    }
    throw new Error('Commons upload stopped: ' + JSON.stringify(u.warnings || u));
  }

  // ---------- iNaturalist: panel ----------
  const OBS_LINK_RE = /\/observations\/(\d+)(?:[/?#]|$)/;

  function inat() {
    let shownFor = null, panel = null;
    const tick = () => {
      const m = location.pathname.match(/^\/observations\/(\d+)/);
      const id = m ? m[1] : null;
      if (id === shownFor) return;
      shownFor = id;
      panel?.remove();
      panel = null;
      if (id && document.body) panel = buildPanel(id);
      else if (id) shownFor = null; // body not ready yet; retry
    };
    setInterval(tick, 700);
    domReady().then(tick);
    if (CONFIG.hoverPopups) domReady().then(hoverPopups);
    if (CONFIG.badges) domReady().then(startBadges);
    if (CONFIG.licenseFilter) domReady().then(licenseFilter);
    if (CONFIG.badgeFilter) domReady().then(startWikiMode);
  }

  // ---------- iNaturalist: badges on observation cards ----------
  // green: infobox has an image · orange: image narrower than CONFIG.minImageWidth · red: taxobox without an image
  // grey: no article, or the article has no taxobox
  const BADGE_COLORS = { ok: '#14866d', small: '#e8740c', none: '#d33', missing: '#a2a9b1' };
  const CARD_SEL = '.thumbnail, .ObservationsGridCell, .observation, tr';
  const badgeState = new Map();       // obs id → { status, tip, article }
  const sizeCache = new Map();        // file → Promise<{ width, height } | null>

  // Many articles in a few requests (50 per request), following redirects. Returns Map(requested title → article).
  async function articlesBatch(titles, fresh) {
    const out = new Map(), need = [];
    for (const t of new Set(titles)) {
      const c = artCache.get(t);
      if (!fresh && c && Date.now() - c.t < ART_TTL) out.set(t, c.art); else need.push(t);
    }
    for (let k = 0; k < need.length; k += 50) {
      const chunk = need.slice(k, k + 50);
      const pages = [], norm = [], redir = [];
      let cont = {};
      do {
        const r = await en.get({ action: 'query', prop: 'revisions|pageprops', rvprop: 'content|timestamp', rvslots: 'main', ppprop: 'wikibase_item', titles: chunk.join('|'), redirects: 1, ...cont });
        pages.push(...(r.query.pages || [])); norm.push(...(r.query.normalized || [])); redir.push(...(r.query.redirects || []));
        cont = r.continue || null;
      } while (cont);
      for (const t of chunk) {
        let x = t;
        for (const n of norm) if (n.from === x) x = n.to;
        for (const n of redir) if (n.from === x) x = n.to;
        const pg = pages.filter(p => p.title === x).find(p => p.revisions) || pages.find(p => p.title === x);
        const art = !pg || pg.missing || pg.invalid ? { missing: true, title: x }
          : pg.revisions ? { title: pg.title, text: pg.revisions[0].slots.main.content, baseTs: pg.revisions[0].timestamp, curTs: null, qid: pg.pageprops?.wikibase_item || null }
          : null;
        if (!art) { out.set(t, await cachedArticle(t, true)); continue; }   // content cut off by the batch limit: fetch alone
        artCache.set(t, { art, t: Date.now() });
        capMap(artCache, CACHE_CAP.art);
        out.set(t, art);
      }
    }
    return out;
  }

  function imageSizes(files) {
    const todo = [...new Set(files)].filter(f => !sizeCache.has(f));
    for (let k = 0; k < todo.length; k += 50) {
      const chunk = todo.slice(k, k + 50);
      const p = en.get({ action: 'query', prop: 'imageinfo', iiprop: 'size', titles: chunk.map(f => 'File:' + f).join('|') }).then(r => {
        const m = new Map();
        const norm = Object.fromEntries((r.query.normalized || []).map(n => [n.from, n.to]));
        for (const f of chunk) {
          const t = norm['File:' + f] || 'File:' + f;
          const ii = r.query.pages.find(pg => pg.title === t)?.imageinfo?.[0];
          m.set(f, ii ? { width: ii.width, height: ii.height } : null);
        }
        return m;
      });
      for (const f of chunk) sizeCache.set(f, p.then(m => m.get(f)).catch(() => { sizeCache.delete(f); return null; }));
      capMap(sizeCache, CACHE_CAP.size);
    }
    return Promise.all(files.map(f => sizeCache.get(f) || Promise.resolve(null)));
  }

  // Wikipedia status for each item of list ({ id, taxon }); returns Map(id → { status, tip, article, size? }).
  async function resolveStatuses(list, fresh) {
    const badgeState = new Map();
    const parentIds = list.filter(o => o.taxon && o.taxon.rank in INFRA).map(o => o.taxon.parent_id);
    const items = await taxonItems([...list.map(o => o.taxon?.id), ...parentIds]);
    const itemOf = id => items[[...list.map(o => o.taxon?.id), ...parentIds].findIndex(x => String(x) === String(id))];
    const first = new Map(list.filter(o => o.taxon).map(o => [o.id, itemOf(o.taxon.id)?.enTitle || o.taxon.name]));
    const arts = await articlesBatch([...first.values()], fresh);
    // Missing sitelink target → the name; missing infraspecific article → the species.
    const second = new Map();
    for (const o of list) {
      if (!o.taxon) continue;
      let a = arts.get(first.get(o.id));
      if (a?.missing && first.get(o.id) !== o.taxon.name) second.set(o.id, o.taxon.name);
      else if (a?.missing && o.taxon.rank in INFRA) second.set(o.id, itemOf(o.taxon.parent_id)?.enTitle || o.taxon.name.split(' ').slice(0, 2).join(' '));
    }
    const arts2 = second.size ? await articlesBatch([...second.values()], fresh) : new Map();
    const resolved = new Map(list.map(o => [o.id, second.has(o.id) ? arts2.get(second.get(o.id)) : arts.get(first.get(o.id))]));
    const singles = [];
    for (const o of list) {
      const art = resolved.get(o.id);
      if (!o.taxon || !art || art.missing) { badgeState.set(o.id, { status: 'missing', tip: `No Wikipedia article for ${o.taxon?.name || 'this taxon'}` }); continue; }
      if (isHybridTaxon(o.taxon) !== articleIsHybrid(art)) { badgeState.set(o.id, { status: 'missing', tip: `${art.title} is ${isHybridTaxon(o.taxon) ? 'not about this hybrid' : 'about a hybrid'}` }); continue; }
      const info = getInfoboxImage(art.text);
      if (!info) badgeState.set(o.id, { status: 'missing', tip: `${art.title}: no taxobox`, article: art.title });
      else if (info.kind === 'none' && info.image2) singles.push([o.id, art.title, info.image2, ' (in image2, the second slot; no main image)']);
      else if (info.kind === 'none') badgeState.set(o.id, { status: 'none', tip: `${art.title}: infobox has no image`, article: art.title });
      else if (info.kind !== 'file') badgeState.set(o.id, { status: 'ok', tip: `${art.title}: infobox uses a template (${info.kind === 'set' ? 'image set' : 'crop'})`, article: art.title });
      else singles.push([o.id, art.title, info.image]);
    }
    const sizes = await imageSizes(singles.map(x => x[2]));
    singles.forEach(([id, title, file, where = ''], k) => {
      const st = { article: title, size: { file, where, sz: sizes[k] } };
      sizeStatus(st);
      badgeState.set(id, st);
    });
    return badgeState;
  }

  // Compute badge states for observations (full iNat records), then paint their cards.
  async function computeBadges(list, fresh) {
    for (const [id, st] of await resolveStatuses(list, fresh)) badgeState.set(id, st);
    capMap(badgeState, CACHE_CAP.badge);
    // Hollow dot when none of the observation's photos has a usable license.
    for (const o of list) {
      const st = badgeState.get(o.id);
      if (!st) continue;
      const photos = o.observation_photos?.length ? o.observation_photos.map(op => op.photo) : (o.photos || []);
      st.eligible = photos.some(p => p.license_code in LICENSES);
      if (st.size) sizeStatus(st);
      else if (!st.eligible && !st.tip.startsWith('No usable photos')) st.tip = `No usable photos (license) · ${st.tip}`;
    }
    paintBadges();
  }

  // Status and tooltip for a single image, from its size and the current minimum width.
  function sizeStatus(st) {
    const { file, where, sz } = st.size;
    const small = !!sz && sz.width < CONFIG.minImageWidth;
    st.status = small ? 'small' : 'ok';
    st.tip = (st.eligible === false ? 'No usable photos (license) · ' : '')
      + `${st.article}: ${file}${where}${sz ? ` (${sz.width}×${sz.height}px${small ? `, narrower than ${CONFIG.minImageWidth}px` : ''})` : ''}`;
  }

  function cardsByObs() {
    const here = location.pathname.match(/^\/observations\/(\d+)/)?.[1];
    const map = new Map(), wmOn = document.documentElement.classList.contains('inat-wm');
    for (const a of document.querySelectorAll('a[href*="/observations/"]')) {
      if (a.closest('[data-inat-infobox-panel]')) continue;
      const m = a.getAttribute('href').match(OBS_LINK_RE);
      if (!m || m[1] === here) continue;
      if (wmOn && a.closest('#result-grid')) continue;   // iNaturalist's own grid, collapsed under Wikipedia mode
      // The walk is cached on the anchor (null included, as a cached miss); undefined means not yet looked up.
      let card = a._inatCard;
      if (card === undefined || (card && !card.isConnected)) card = a._inatCard = a.closest(CARD_SEL);
      if (!card) continue;
      if (!map.has(m[1])) map.set(m[1], new Set());
      map.get(m[1]).add(card);
    }
    return map;
  }

  function paintBadges() {
    const fresh = [];                  // [host, st] still needing a badge element
    const todo = [];                   // [badge, st] to style
    for (const [id, cards] of cardsByObs()) {
      const st = badgeState.get(id) || badgeState.get(+id);
      if (!st) continue;
      for (const card of cards) {
        const host = card.tagName === 'TR' ? (card.cells[0] || card) : card;
        const b = host.querySelector(':scope > [data-inat-badge]');
        if (b) todo.push([b, st]); else fresh.push([host, st]);
      }
    }
    // Every style read happens before any write. Creating badges one at a time put a getComputedStyle
    // between each createElement and append, so the browser flushed layout once per card.
    const statics = fresh.map(([host]) => getComputedStyle(host).position === 'static');
    fresh.forEach(([host, st], i) => {
      const b = document.createElement('span');
      b.dataset.inatBadge = '1';
      if (statics[i]) host.style.position = 'relative';
      host.append(b);
      todo.push([b, st]);
    });
    for (const [b, st] of todo) {
      b.title = st.tip;
      const c = BADGE_COLORS[st.status];
      b.style.cssText = `position:absolute;top:6px;right:6px;width:14px;height:14px;border-radius:50%;z-index:5;box-sizing:border-box;`
        + (st.eligible === false
          ? `background:rgba(255,255,255,.85);border:3px solid ${c};box-shadow:0 0 0 1px rgba(0,0,0,.25)`
          : `background:${c};border:2px solid #fff;box-shadow:0 0 0 1px rgba(0,0,0,.35)`);
    }
    if (wm) updateFilterBox();
  }

  // ---------- iNaturalist: Wikipedia mode (search page) ----------
  // Replaces the results grid with observations whose taxon matches the chosen Wikipedia statuses.
  // 1. /observations/species_counts with the page's own search parameters, restricted to Wikimedia-compatible licenses
  // 2. Wikipedia status per taxon (same lookups as the badges)
  // 3. /observations?taxon_id=<matching taxa> in the page's sort order (merged across chunks of WM_CHUNK taxa)
  const WM_KEY = 'inatInfobox.wikiMode', FILTER_KEY = 'inatInfobox.wikiFilter';
  const FILTER_DEFAULT = { ok: false, small: true, none: true, missing: false };
  const WM_MAX_TAXA = 5000, WM_CHUNK = 400, WM_PAGE = 48, WM_SCAN_CAP = 10000;
  // Wikipedia mode's own settings in the address bar (iNaturalist ignores them; they are left out of its queries):
  //   wikipedia_mode=1|0 · wikipedia_status=none,small,ok,missing · wikipedia_start=<result #> · wikipedia_minwidth=<px>
  const WP_URL = { mode: 'wikipedia_mode', status: 'wikipedia_status', start: 'wikipedia_start', width: 'wikipedia_minwidth' };
  const WP_STATUSES = ['none', 'small', 'ok', 'missing'];
  const WM_UI_PARAMS = ['view', 'subview', 'page', 'per_page', 'tab', 'photo_license', 'photos', ...Object.values(WP_URL)];
  let badgeFilter = (() => { try { return { ...FILTER_DEFAULT, ...JSON.parse(localStorage.getItem(FILTER_KEY) || '{}') }; } catch (e) { return { ...FILTER_DEFAULT }; } })();
  let wikiMode = (() => { try { return localStorage.getItem(WM_KEY) === '1'; } catch (e) { return false; } })();
  let wm = null, wmBox = null, filterBox = null, filterOpen = false;
  const taxonStatus = new Map();   // taxon id → status (as resolveStatuses), cached for the session
  const isSearchPage = () => /^\/observations\/?$/.test(location.pathname);

  // iNaturalist asks API clients to stay around one request per second.
  // Paced by request()'s shared iNaturalist budget.
  const inatGet = (url, priority) => request('GET', url, { priority });


  // The page's search parameters, limited to observations with a Wikimedia-compatible photo license.
  function wmParams() {
    const p = new URLSearchParams(location.search);
    const chosen = (p.get('photo_license') || '').toLowerCase().split(',').map(x => x.trim()).filter(l => WM_LICENSES.includes(l));
    for (const k of WM_UI_PARAMS) p.delete(k);
    p.set('photos', 'true');
    const ob = p.get('order_by');
    if (ob && ob.startsWith('observations.')) p.set('order_by', ob.slice(13));
    p.set('photo_license', (chosen.length ? chosen : WM_LICENSES).join(','));
    return p;
  }
  const qs = p => p.toString().replace(/%2C/gi, ',');
  // "Start at result #": per search (its parameters), remembered; used when observations are checked in order.
  const SKIP_KEY = 'inatInfobox.wikiSkip';
  const skipStore = () => { try { return JSON.parse(localStorage.getItem(SKIP_KEY) || '{}'); } catch (e) { return {}; } };
  const wmSkip = () => Math.max(0, +(skipStore()[qs(wmParams())] || 0));
  function setWmSkip(n) {
    const st = skipStore(), k = qs(wmParams());
    if (n > 0) st[k] = n; else delete st[k];
    const keys = Object.keys(st); while (keys.length > 50) delete st[keys.shift()];
    try { localStorage.setItem(SKIP_KEY, JSON.stringify(st)); } catch (e) {}
  }
  const wmMatch = st => { if (st.size) sizeStatus(st); return !!badgeFilter[st.status]; };

  // Settings given in the address bar win, and are remembered like settings made in the box.
  function setMinWidth(v) {
    CONFIG.minImageWidth = v;
    try { localStorage.setItem(MINW_KEY, String(v)); } catch (e) {}
    for (const st of badgeState.values()) if (st.size) sizeStatus(st);
    paintBadges();
  }
  let wpLastSearch = null;
  const wpReAdded = new Set();
  const wpBase = () => { const p = new URLSearchParams(location.search); for (const k of Object.values(WP_URL)) p.delete(k); return qs(p); };
  function readWmUrl() {
    if (location.search === wpLastSearch) return;
    wpLastSearch = location.search;
    const p = new URLSearchParams(location.search);
    if (p.has(WP_URL.mode)) {
      wikiMode = !/^(0|false|off|no)$/i.test(p.get(WP_URL.mode));
      try { localStorage.setItem(WM_KEY, wikiMode ? '1' : '0'); } catch (e) {}
      if (!wikiMode) stopWm();
    }
    if (p.has(WP_URL.status)) {
      const want = p.get(WP_URL.status).toLowerCase().split(',').map(x => x.trim());
      if (want.some(x => WP_STATUSES.includes(x))) {
        for (const k of WP_STATUSES) badgeFilter[k] = want.includes(k);
        try { localStorage.setItem(FILTER_KEY, JSON.stringify(badgeFilter)); } catch (e) {}
      }
    }
    if (p.has(WP_URL.start)) { const v = parseInt(p.get(WP_URL.start), 10); if (v >= 1 && v - 1 !== wmSkip()) setWmSkip(v - 1); }
    if (p.has(WP_URL.width)) { const v = parseInt(p.get(WP_URL.width), 10); if (v > 0 && v !== CONFIG.minImageWidth) setMinWidth(v); }
    // iNaturalist rewrites the address when its own filters change, dropping these: put them back once per search.
    if (wikiMode && !p.has(WP_URL.mode) && !wpReAdded.has(wpBase())) { wpReAdded.add(wpBase()); writeWmUrl(); }
  }
  // The address bar shows the current settings (replaceState: no reload, no new history entry).
  function writeWmUrl() {
    const u = new URL(location.href);
    for (const k of Object.values(WP_URL)) u.searchParams.delete(k);
    if (wikiMode) {
      u.searchParams.set(WP_URL.mode, '1');
      u.searchParams.set(WP_URL.status, WP_STATUSES.filter(k => badgeFilter[k]).join(','));
      if (wmSkip()) u.searchParams.set(WP_URL.start, String(wmSkip() + 1));
      u.searchParams.set(WP_URL.width, String(CONFIG.minImageWidth));
    }
    const href = u.href.replace(/%2C/gi, ',');
    if (href !== location.href) history.replaceState(history.state, '', href);
    wpLastSearch = location.search;
  }

  // Statuses are also saved in this browser (iNaturalist's site storage) for 7 days, so another search or a reload
  // doesn't check the same taxa on Wikipedia again. Wikipedia's own site can't read this storage, nor iNaturalist the
  // queue's: browsers keep each site's storage apart.
  const WM_STATUS_DAYS = 7;
  async function classifyTaxa(taxa) {
    const unknown = taxa.filter(t => !taxonStatus.has(t.id));
    if (unknown.length) {
      const saved = await qdb.getMany(unknown.map(t => 'wm|' + t.id)).catch(e => { log('saved statuses', e); return new Map(); });
      for (const t of unknown) { const v = saved.get('wm|' + t.id); if (v?.st && Date.now() - v.t < 864e5 * WM_STATUS_DAYS) taxonStatus.set(t.id, v.st); }
    }
    const need = taxa.filter(t => !taxonStatus.has(t.id));
    for (let k = 0; k < need.length; k += 250) {
      const chunk = need.slice(k, k + 250);
      const m = await resolveStatuses(chunk.map(t => ({ id: 't' + t.id, taxon: t })));
      for (const t of chunk) taxonStatus.set(t.id, m.get('t' + t.id) || { status: 'missing', tip: `No Wikipedia article for ${t.name}` });
      qdb.put(chunk.map(t => ['wm|' + t.id, { st: taxonStatus.get(t.id), t: Date.now() }])).catch(e => log('saving statuses', e));
      capMap(taxonStatus, CACHE_CAP.status);
    }
  }

  // Sort key for merging chunks, from the page's order_by.
  function sortKey(order) {
    if (order === 'observed_on') return o => o.time_observed_at || o.observed_on || '';
    if (order === 'updated_at') return o => o.updated_at || '';
    if (order === 'votes') return o => o.cached_votes_total ?? o.faves_count ?? 0;
    if (order === 'random') return null;
    return o => o.id;   // created_at / id / default ("date added")
  }

  function stopWm() {
    if (wm) { wm.abort = true; wm.observer?.disconnect(); wm.imgObs?.disconnect(); }
    wm = null;
    wmBox?.remove(); wmBox = null;
    document.documentElement.classList.remove('inat-wm');
  }

  // iNaturalist's Map / Grid / List buttons. The scan reads the text of every button and link on the
  // page, so the result is kept while it stays connected; a miss waits 2 s before scanning again.
  let viewToggleEl = null, viewToggleAt = 0;
  function viewToggle() {
    if (viewToggleEl?.isConnected) return viewToggleEl;
    const now = Date.now();
    if (viewToggleEl === null && now - viewToggleAt < 2000) return null;
    viewToggleAt = now;
    const b = [...document.querySelectorAll('button, a, label, .btn')].find(e => e.textContent.trim() === 'Grid' && !e.closest('[data-inat-infobox-panel]'));
    return (viewToggleEl = b ? (b.closest('.btn-group') || b.parentElement) : null);
  }

  // Our grid goes right before iNaturalist's, which is collapsed (kept in the layout so its own infinite scroll stays idle).
  function wmMount() {
    const grid = document.getElementById('result-grid');
    if (!grid) return false;
    if (!document.getElementById('inat-wm-css')) {
      const css = document.createElement('style');
      css.id = 'inat-wm-css';
      // iNaturalist's grid: parked far below the window (fixed, so it adds no scroll height). Its infinite scroll then
      // never sees its bottom and stops loading pages that nobody sees.
      css.textContent = 'html.inat-wm #result-grid{position:fixed!important;top:0!important;left:0!important;transform:translateY(1000000px)!important;height:0!important;min-height:0!important;overflow:hidden!important;visibility:hidden!important;padding:0!important;margin:0!important;pointer-events:none!important}'
        + '[data-inat-wm] .observation-grid-cell{display:flex}'
        + '[data-inat-wm] .wm-meta{color:#666;font-size:11px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}';
      document.head.append(css);
    }
    const anchor = grid.closest('[ng-include]') || grid;
    if (!wmBox || !wmBox.isConnected || wmBox.nextElementSibling !== anchor) {
      wmBox?.remove();
      wmBox = document.createElement('div');
      wmBox.dataset.inatWm = '1';
      wmBox.className = 'grid container container-fixed';
      wmBox.addEventListener('click', e => { if (e.target.closest('[data-wmsend]') && wm) { e.preventDefault(); wmSend(wm); } });
      wmBox.innerHTML = '<div data-wmh style="padding:8px 0 10px;font:13px/1.4 sans-serif;color:#202122"></div><div data-wmg class="row grid d-flex flex-wrap"></div><div data-wms style="height:1px"></div><div data-wmf style="padding:16px 0;text-align:center;color:#54595d;font:13px sans-serif"></div>';
      anchor.before(wmBox);
      if (wm) { wm.rendered = 0; wm.observer?.disconnect(); wm.observer = null; wm.imgObs?.disconnect(); wm.imgObs = null; wmScroll(wm); }
    }
    document.documentElement.classList.add('inat-wm');
    // The view buttons float over the top of the results area: start our header below them.
    const tg = viewToggle();
    if (tg && tg.offsetParent) {
      wmBox.style.paddingTop = '0px';
      const d = tg.getBoundingClientRect().bottom - wmBox.getBoundingClientRect().top;
      wmBox.style.paddingTop = d > 0 ? Math.ceil(d + 4) + 'px' : '0px';
    }
    return true;
  }

  function wmHeader(run) {
    if (!wmBox || wm !== run) return;
    const lic = wmParams().get('photo_license').split(',').map(l => ({ cc0: 'CC0', 'cc-by': 'CC-BY', 'cc-by-sa': 'CC-BY-SA' }[l])).join(', ');
    const n = x => x.toLocaleString('en-US');
    const what = run.error ? `<span style="color:#d33">Error: ${esc(run.error)}</span>`
      : run.mode === 'scan'
        ? (run.preparing && !run.scanned
          ? `Preparing: ${run.slices?.length > 1 ? `loading ${run.slices.length} ranges of this search sorted the same way (${run.prepared || 0} of ${run.slices.length})` : 'counting observations'}…`
            + (run.scanTotal ? ` · ${n(run.scanTotal)} observations` : '')
          : `<b>${n(run.found)}</b> matching observation${run.found === 1 ? '' : 's'} found · ${n(run.scanned)} of ${n(run.scanLimit ?? run.scanTotal ?? 0)} checked${run.skipLeft > 0 ? ` (skipping to #${n(run.skip + 1)})` : ''}${run.scanEnd ? '' : '…'}`)
          + ` <span style="color:#54595d">(this search has ${n(run.taxaTotal)} species, so observations are checked in order instead of species first)</span>`
          + (run.skip ? ` · started at result #${n(run.skip + 1)}` : '')
          + (run.sliceCapped ? ` · <span style="color:#ac6600">stopped: past this point iNaturalist's 10,000-result limit per query would leave gaps in the order</span>` : '')
          + (run.scanTotal > run.scanLimit ? ` · <span style="color:#ac6600">iNaturalist pages through only the first ${n(WM_SCAN_CAP)} observations for this sort order</span>` : '')
      : run.phase === 'taxa' ? `Checking Wikipedia for species… ${n(run.checked)}${run.taxaTotal != null ? ` of ${n(Math.min(run.taxaTotal, WM_MAX_TAXA))}` : ''}`
      : `<b>${n(run.obsTotal)}</b> observation${run.obsTotal === 1 ? '' : 's'} of <b>${n(run.matched.length)}</b> species`
        + (run.checking ? ` <span style="color:#54595d">(still checking species: ${n(run.checked)} of ${n(Math.min(run.taxaTotal, WM_MAX_TAXA))})</span>`
          : ` <span style="color:#54595d">(of ${n(run.checked)} species in this search)</span>`);
    const capped = run.mode !== 'scan' && run.taxaTotal > WM_MAX_TAXA ? ` · <span style="color:#ac6600">only the ${n(WM_MAX_TAXA)} most-observed species were checked; narrow the search to see the rest</span>` : '';
    const send = wmSendable(run);
    wmBox.querySelector('[data-wmh]').innerHTML = `<b>Wikipedia mode</b> · ${what} · photos licensed ${lic}${capped}`
      + (send.length ? ` <button data-wmsend title="Opens the photo queue on Wikipedia with these articles as its source" style="margin-left:6px;padding:2px 8px;border:1px solid #36c;border-radius:3px;background:#36c;color:#fff;cursor:pointer;font:bold 12px sans-serif">Send ${n(send.length)} article${send.length === 1 ? '' : 's'} to the queue</button>` : '');
    updateFilterBox();
  }

  // Articles of the matching taxa whose infobox has no image (the queue fills empty infoboxes only); in scan mode,
  // those found so far.
  function wmSendable(run) {
    const taxa = run.mode === 'scan' ? [...(run.hitTaxa?.values() || [])] : run.matched.map(x => x.taxon);
    const out = new Map();
    for (const t of taxa) { const st = taxonStatus.get(t.id); if (st?.article && st.status === 'none' && !out.has(st.article)) out.set(st.article, { title: st.article, inat: t.id }); }
    return [...out.values()];
  }
  function wmSend(run) {
    const items = wmSendable(run);
    if (!items.length) return;
    if (!gmOk) return alert('Sending to the queue needs the userscript manager’s storage (GM_setValue), which isn’t available here.');
    const p = new URLSearchParams(location.search);
    for (const k of Object.values(WP_URL)) p.delete(k);
    GM_setValue(SENT_KEY, JSON.stringify({ at: Date.now(), search: 'https://www.inaturalist.org/observations?' + qs(p), items }));
    window.open(`https://en.wikipedia.org/wiki/${QUEUE_PAGE_NAME}?source=sent`, '_blank');
  }
  async function wmRun() {
    const params = wmParams();
    const key = qs(params) + '|' + JSON.stringify(badgeFilter) + '|' + CONFIG.minImageWidth + '|' + wmSkip();
    if (wm?.key === key) return;
    if (wm) { wm.abort = true; wm.observer?.disconnect(); wm.imgObs?.disconnect(); wm.imgObs = null; }
    const run = wm = { key, params, phase: 'taxa', checked: 0, taxaTotal: null, matched: [], obsTotal: 0, streams: [], queue: [], rendered: 0, done: false, abort: false };
    if (wmBox) { wmBox.querySelector('[data-wmg]').innerHTML = ''; wmBox.querySelector('[data-wmf]').textContent = ''; }
    wmHeader(run);
    const order = params.get('order_by') || 'created_at', dir = (params.get('order') || 'desc').toLowerCase();
    run.key_ = sortKey(order); run.dir = dir === 'asc' ? 1 : -1;
    run.checking = true;
    try {
      // Results start after the first batch of species; later batches add their matches as new streams.
      for (let page = 1; ; page++) {
        const sp = new URLSearchParams(params); sp.set('per_page', '500'); sp.set('page', page);
        const r = await inatGet('https://api.inaturalist.org/v1/observations/species_counts?' + qs(sp));
        if (run.abort) return;
        run.taxaTotal = r.total_results;
        if (page === 1 && r.total_results > WM_MAX_TAXA) {
          // Too many species to check them all first: walk the observations in the page's sort order instead,
          // checking each new taxon as it comes up. No species limit; slower to fill when matches are rare.
          Object.assign(run, { mode: 'scan', phase: 'obs', checking: false, scanBuf: [], scanned: 0, found: 0, scanPage: 0, cursor: null,
            byId: ['created_at', 'id'].includes(order), skip: wmSkip(), skipLeft: wmSkip() });
          wmHeader(run);
          wmScroll(run);
          return;
        }
        const batch = r.results.filter(x => x.taxon);
        await classifyTaxa(batch.map(x => x.taxon));
        if (run.abort) return;
        run.checked += batch.length;
        const hits = batch.filter(x => wmMatch(taxonStatus.get(x.taxon.id)));   // species counts: per taxon, observers unknown here
        run.matched.push(...hits);
        run.obsTotal += hits.reduce((a, x) => a + x.count, 0);
        for (let k = 0; k < hits.length; k += WM_CHUNK) run.streams.push({ ids: hits.slice(k, k + WM_CHUNK).map(x => x.taxon.id), page: 0, buf: [], done: false });
        const last = !r.results.length || page * 500 >= Math.min(run.taxaTotal, WM_MAX_TAXA);
        if (last) run.checking = false;
        if (run.phase === 'taxa') { run.phase = 'obs'; wmHeader(run); wmScroll(run); }
        else { wmHeader(run); run.kick?.(); }
        if (last) break;
      }
    } catch (e) {
      if (run.abort) return;
      run.error = e.message || String(e);
      log('Wikipedia mode failed', e);
      wmHeader(run);
    }
  }

  async function fetchStream(run, s) {
    s.page++;
    const sp = new URLSearchParams(run.params);
    sp.set('taxon_id', s.ids.join(','));
    sp.set('per_page', run.streams.length > 1 ? '50' : '100');
    sp.set('page', s.page);
    const r = await inatGet('https://api.inaturalist.org/v1/observations?' + qs(sp));
    s.buf.push(...r.results.map(trimObs));
    if (!r.results.length || s.page * +sp.get('per_page') >= r.total_results || s.page * +sp.get('per_page') >= 10000) s.done = true;
  }

  // Scan mode: the next page of observations in the page's own order, keeping those whose taxon matches.
  // Sorted by date added, an id cursor reaches every observation; other sort orders stop at iNaturalist's 10,000-result limit.
  // The next observations of the search in its own order (up to a page).
  // Sorted by date added: an id cursor reaches every observation. Other orders (faves…) are capped by iNaturalist at
  // 10,000 results per query, so a bigger search is split into id ranges, each sorted the same way, and merged:
  // the merge stays exact until one range runs into its own 10,000 cap.
  const WM_SLICES = 16;
  async function nextRaw(run) {
    const sp = new URLSearchParams(run.params);
    sp.set('per_page', '200');
    if (run.byId) {
      sp.set('order_by', 'id');
      if (run.cursor != null) sp.set(run.dir < 0 ? 'id_below' : 'id_above', run.cursor);
      const r = await inatGet('https://api.inaturalist.org/v1/observations?' + qs(sp));
      run.scanTotal ??= r.total_results; run.scanLimit ??= run.scanTotal;
      if (r.results.length) run.cursor = r.results[r.results.length - 1].id;
      if (r.results.length < 200) run.rawEnd = true;
      return r.results.map(trimObs);
    }
    if (!run.slices) {
      const one = (order) => { const q = new URLSearchParams(run.params); q.set('per_page', '1'); q.set('order_by', 'id'); q.set('order', order); return inatGet('https://api.inaturalist.org/v1/observations?' + qs(q)); };
      run.preparing = true; wmHeader(run);
      const first = await one('asc');
      run.scanTotal = first.total_results;
      if (run.scanTotal <= WM_SCAN_CAP || !first.results.length) { run.slices = [{ lo: null, hi: null, page: 0, buf: [], done: false }]; run.scanLimit = Math.min(run.scanTotal, WM_SCAN_CAP); }
      else {
        const last = await one('desc');
        const lo = first.results[0].id - 1, hi = last.results[0].id + 1, step = Math.ceil((hi - lo) / WM_SLICES);
        run.slices = Array.from({ length: WM_SLICES }, (_, k) => ({ lo: lo + k * step, hi: Math.min(hi, lo + (k + 1) * step + 1), page: 0, buf: [], done: false }));
        run.scanLimit = run.scanTotal;
      }
      wmHeader(run);
    }
    const fill = async sl => {
      const q = new URLSearchParams(sp);
      q.set('page', ++sl.page);
      if (sl.lo != null) { q.set('id_above', sl.lo); q.set('id_below', sl.hi); }
      const r = await inatGet('https://api.inaturalist.org/v1/observations?' + qs(q));
      sl.buf.push(...r.results.map(trimObs));
      if (sl.page === 1) { run.prepared = (run.prepared || 0) + 1; wmHeader(run); }
      const reach = Math.min(r.total_results, WM_SCAN_CAP);
      if (!r.results.length || sl.page * 200 >= reach) { sl.done = true; sl.capped = r.total_results > WM_SCAN_CAP; }
    };
    // Each query sorted by faves takes several seconds, so ranges load in parallel (started a second apart) and the
    // next page of a range is requested while its current one is still being used.
    const load = sl => (sl.pending ||= fill(sl).finally(() => { sl.pending = null; }));
    const out = [];
    while (out.length < 200 && !run.abort) {
      const empty = run.slices.filter(sl => !sl.buf.length && !sl.done);
      if (empty.length) { await Promise.all(empty.map(load)); if (run.abort) return out; continue; }
      // A range that hit its cap would hide what comes after it: stop there.
      if (run.slices.some(sl => sl.capped && !sl.buf.length)) { run.rawEnd = true; run.sliceCapped = true; break; }
      const ready = run.slices.filter(sl => sl.buf.length);
      if (!ready.length) { run.rawEnd = true; break; }
      let best = ready[0];
      if (run.key_) for (const sl of ready) { const a = run.key_(sl.buf[0]), b = run.key_(best.buf[0]); if ((a > b ? 1 : a < b ? -1 : 0) * -run.dir > 0) best = sl; }
      out.push(best.buf.shift());
      if (best.buf.length < 80 && !best.done) load(best).catch(() => {});
    }
    return out;
  }
  async function fetchScan(run) {
    let raw = await nextRaw(run);
    if (run.abort) return;
    run.scanned += raw.length;
    if (run.skipLeft > 0) { const d = Math.min(run.skipLeft, raw.length); raw = raw.slice(d); run.skipLeft -= d; }
    const obs = raw.filter(o => o.taxon && o.taxon.rank_level <= 10);
    await classifyTaxa([...new Map(obs.map(o => [o.taxon.id, o.taxon])).values()]);
    if (run.abort) return;
    const hits = obs.filter(o => { const st = taxonStatus.get(o.taxon.id); return st && wmMatch(st) && !wmExcluded(run, o) && !blocked.of(o.user); });
    run.found += hits.length;
    run.scanBuf.push(...hits);
    run.hitTaxa ||= new Map();
    for (const o of hits) run.hitTaxa.set(o.taxon.id, o.taxon);
    if (run.rawEnd || run.scanned >= run.scanLimit) run.scanEnd = true;
    wmHeader(run);
  }
  async function takeScan(run, n) {
    const out = [];
    while (out.length < n && !run.abort) {
      if (!run.scanBuf.length) {
        if (run.scanEnd) { run.done = true; break; }
        if (out.length) break;          // show matches page by page instead of waiting for a full batch
        await fetchScan(run);
        continue;
      }
      const o = run.scanBuf.shift();
      if (!wmExcluded(run, o)) out.push(o);
    }
    return out;
  }

  // Next n observations across streams, in the page's sort order.
  async function takeObs(run, n) {
    if (run.mode === 'scan') return takeScan(run, n);
    const out = [];
    while (out.length < n && !run.abort) {
      const live = run.streams.filter(s => s.buf.length || !s.done);
      if (!live.length) { if (!run.checking) run.done = true; break; }
      for (const s of live) if (!s.buf.length && !s.done) { await fetchStream(run, s); if (run.abort) return out; }
      const ready = run.streams.filter(s => s.buf.length);
      if (!ready.length) continue;
      let best = ready[0];
      if (run.key_) for (const s of ready) { const a = run.key_(s.buf[0]), b = run.key_(best.buf[0]); if ((a > b ? 1 : a < b ? -1 : 0) * -run.dir > 0) best = s; }
      const o = best.buf.shift();
      if (!wmExcluded(run, o)) out.push(o);
    }
    return out;
  }

  // After an edit to an article: drop that article's taxa from the current results (cards, queue, counts).
  const wmTaxonId = o => [o.taxon?.id, ...(o.taxon?.ancestor_ids || []).slice().reverse()];
  const wmExcluded = (run, o) => !!run.excluded && wmTaxonId(o).some(id => run.excluded.has(id));
  function wmTaxonSet(obsId, article) {
    const run = wm;
    if (!run || !article) return;
    const tids = new Set([...taxonStatus].filter(([, st]) => st.article === article).map(([id]) => id));
    const o = run.shown?.find(x => String(x.id) === String(obsId));
    if (o?.taxon) tids.add(o.taxon.id);
    for (const id of tids) taxonStatus.delete(id);   // re-checked on the next search
    qdb.put([...tids].map(id => ['wm|' + id, { st: null, t: 0 }])).catch(e => log('clearing statuses', e));
    run.excluded ||= new Set();
    tids.forEach(id => run.excluded.add(id));
    const gone = run.matched.filter(x => run.excluded.has(x.taxon.id));
    run.matched = run.matched.filter(x => !run.excluded.has(x.taxon.id));
    run.obsTotal = Math.max(0, run.obsTotal - gone.reduce((a, x) => a + x.count, 0));
    const removed = new Set((run.shown || []).filter(x => wmExcluded(run, x)).map(x => String(x.id)));
    run.shown = (run.shown || []).filter(x => !removed.has(String(x.id)));
    const queued = run.queue.length + (run.scanBuf?.length || 0);
    run.queue = run.queue.filter(x => !wmExcluded(run, x));
    if (run.scanBuf) run.scanBuf = run.scanBuf.filter(x => !wmExcluded(run, x));
    if (run.mode === 'scan') run.found = Math.max(0, run.found - removed.size - (queued - run.queue.length - run.scanBuf.length));
    run.rendered = run.shown.length;
    // Matched on the cell's own id: a parked card has no a.photo to look at. Removing a node does not
    // release it from an IntersectionObserver, so it is unobserved first.
    for (const el of wmBox?.querySelectorAll('[data-wmg] [data-obs]') || []) {
      if (!removed.has(el.dataset.obs)) continue;
      run.imgObs?.unobserve(el);
      el.remove();
    }
    wmHeader(run);
    run.kick?.();
  }

  // Badge state for an observation from its taxon (or the matched ancestor, for subspecies under a matched species).
  function wmBadge(o) {
    const t = o.taxon;
    const tid = [t.id, ...(t.ancestor_ids || []).slice().reverse()].find(id => taxonStatus.has(id));
    if (tid == null) return;
    const photos = o.observation_photos?.length ? o.observation_photos.map(op => op.photo) : (o.photos || []);
    const st = { ...taxonStatus.get(tid), eligible: photos.some(p => p.license_code in LICENSES) };
    if (st.size) { st.size = { ...st.size }; sizeStatus(st); }
    badgeState.set(String(o.id), st);
  }

  function wmCard(o) {
    const photos = o.observation_photos?.length ? o.observation_photos.map(op => op.photo) : (o.photos || []);
    const ph = photos.find(p => p.license_code in LICENSES) || photos[0];
    const img = ph?.url ? ph.url.replace(/\/square\./, '/medium.') : '';
    const t = o.taxon, href = `/observations/${o.id}`;
    const sci = t.rank_level <= 10 ? `<i>${esc(t.name)}</i>` : `${esc(t.rank[0].toUpperCase() + t.rank.slice(1))} <i>${esc(t.name)}</i>`;
    const el = document.createElement('div');
    el.className = 'observation observation-grid-cell d-flex';
    el.dataset.obs = o.id;                        // so a parked card (which has no a.photo) is still findable
    if (killers.of(o.user)) { el.style.cssText += ';' + KILL_STYLE; el.title = `${o.user.login} is tagged as having killed animals (observation ${killers.of(o.user).obs})`; }
    el.innerHTML = `<div class="thumbnail borderless d-flex flex-column">
      <a class="photo has-photo" href="${href}" target="_self" style="position:relative;font-size:12px;background-image:url(&quot;${esc(img)}&quot;)">${photos.length > 1 ? `<span title="${photos.length} photos" style="position:absolute;left:6px;bottom:6px;font:bold 12px/1 sans-serif;color:#fff;background:rgba(0,0,0,.55);border-radius:9px;padding:3px 7px">${photos.length} photos</span>` : ''}</a>
      <div class="caption d-flex flex-column flex-grow-1 justify-content-between">
        <a class="userimage" href="/people/${esc(o.user?.login || '')}" target="_self" title="${esc(o.user?.login || '')}" style="background-image:url(&quot;${esc(o.user?.icon_url || '')}&quot;)"></a>
        <span class="title taxon"><a class="display-name" href="${href}" target="_self">${t.preferred_common_name ? `${esc(t.preferred_common_name)}<br>` : ''}${sci}</a></span>
        <div class="wm-meta">${esc(o.observed_on || '')}${o.place_guess ? ' · ' + esc(o.place_guess) : ''}</div>
      </div></div>`;
    return el;
  }

  function wmScroll(run) {
    if (wm !== run || run.phase !== 'obs' || !wmMount()) return;
    const grid = wmBox.querySelector('[data-wmg]'), foot = wmBox.querySelector('[data-wmf]');
    if (!run.observer) {
      if (run.rendered === 0) { grid.innerHTML = ''; run.queue = [...(run.shown || []), ...run.queue]; run.shown = []; }
      run.observer = new IntersectionObserver(es => { if (es.some(e => e.isIntersecting)) more(); }, { rootMargin: '1200px' });
      run.observer.observe(wmBox.querySelector('[data-wms]'));
    }
    run.shown ||= [];
    // Cards well outside the viewport give up their subtree and keep only their height, so the page
    // neither jumps nor holds thousands of live cards; they are rebuilt on the way back. The entry's own
    // boundingClientRect is used for the height, so this forces no layout.
    run.imgObs ||= new IntersectionObserver(es => {
      for (const e of es) {
        if (e.isIntersecting) wmUnpark(e.target);
        else wmPark(e.target, e.boundingClientRect.height);
      }
    }, { rootMargin: '1500px' });
    let busy = false;
    run.kick = () => more();
    async function more() {
      if (busy || run.abort || wm !== run) return;
      busy = true;
      try {
        while (!run.abort && wm === run) {
          let batch = run.queue.splice(0, WM_PAGE);
          if (!batch.length && !run.done) { foot.textContent = 'Loading…'; batch = await takeObs(run, WM_PAGE); }
          if (run.abort || wm !== run) return;
          if (!batch.length && !run.done) { foot.textContent = 'Checking more species…'; break; }
          for (const o of batch) {
            obsCache.set(String(o.id), Promise.resolve(o));   // popups open instantly
            wmBadge(o);
            const card = wmCard(o);
            grid.append(card);
            run.imgObs.observe(card);
            run.shown.push(o);
            run.rendered++;
          }
          capMap(obsCache, CACHE_CAP.obs);
          // run.shown holds the full records so the grid can be rebuilt on a view switch; past this many
          // the oldest are dropped (their cards stay on the page, they are just not re-rendered).
          if (run.shown.length > CACHE_CAP.shown) run.shown.splice(0, run.shown.length - CACHE_CAP.shown);
          paintBadges();
          foot.textContent = run.done && !run.queue.length ? (run.rendered ? 'End of results' : 'No observations match these filters.') : run.checking ? 'Checking more species…' : '';
          const r = wmBox.querySelector('[data-wms]').getBoundingClientRect();
          if ((run.done && !run.queue.length) || r.top > innerHeight + 1200) break;
          if (!wmBox.offsetParent || !wmBox.getBoundingClientRect().height) break;   // hidden (map or list view): wait for the observer
        }
      } catch (e) {
        foot.innerHTML = `<span style="color:#d33">Error: ${esc(e.message || e)}</span>`;
        log('Wikipedia mode load failed', e);
      } finally { busy = false; }
    }
    more();
  }

  // Filter box: the Wikipedia mode switch, the statuses, the minimum width.
  function updateFilterBox() {
    if (!CONFIG.badgeFilter || !isSearchPage()) { filterBox?.remove(); filterBox = null; return; }
    const tg = viewToggle();
    const inline = !!tg;
    if (!filterBox || !filterBox.isConnected || (inline && filterBox.previousElementSibling !== tg) || (!inline && filterBox.dataset.inline)) {
      filterBox?.remove();
      filterBox = document.createElement('div');
      filterBox.dataset.inatInfoboxPanel = '1';
      const look = 'background:#fff;color:#202122;border:1px solid #a2a9b1;border-radius:4px;font:13px/1.4 sans-serif;';
      if (inline) {
        filterBox.dataset.inline = '1';
        filterBox.style.cssText = look + 'position:relative;display:inline-block;vertical-align:top;margin-left:10px;z-index:1000;';
        tg.after(filterBox);
      } else {
        filterBox.style.cssText = look + 'position:fixed;top:70px;right:12px;z-index:10000;box-shadow:0 2px 8px rgba(0,0,0,.2);min-width:210px';
        document.body.append(filterBox);
      }
    }
    placeCtrl(tg);
    // Match the height of the view buttons.
    const bh = tg?.getBoundingClientRect().height;
    const dot = c => `<span style="display:inline-block;width:11px;height:11px;border-radius:50%;vertical-align:-1px;background:${c}"></span>`;
    const row = (k, label, c) => `<label style="display:flex;gap:6px;align-items:center;cursor:pointer;margin:2px 0"><input type="checkbox" data-bf="${k}" ${badgeFilter[k] ? 'checked' : ''}> ${dot(c)} ${label}</label>`;
    const count = wikiMode && wm?.phase === 'obs' ? ` · ${wm.obsTotal.toLocaleString('en-US')}` : wikiMode && wm ? ' · …' : '';
    filterBox.innerHTML = `<div style="display:flex;justify-content:space-between;align-items:center;gap:8px;padding:0 10px;${bh ? `height:${Math.round(bh) - 2}px;` : 'padding:5px 9px;'}background:${wikiMode ? '#eaf3ff' : '#fff'};font-weight:bold;border-radius:4px;white-space:nowrap">
        <label style="display:flex;gap:6px;align-items:center;cursor:pointer;margin:0"><input type="checkbox" data-wmt ${wikiMode ? 'checked' : ''} style="margin:0"> Wikipedia mode${count}</label>
        <span data-bfh style="cursor:pointer;padding:0 3px">${filterOpen ? '−' : '+'}</span></div>
      ${filterOpen ? `<div style="padding:6px 9px;${filterBox.dataset.inline ? 'position:absolute;top:100%;left:-1px;margin-top:4px;background:#fff;border:1px solid #a2a9b1;border-radius:4px;box-shadow:0 2px 8px rgba(0,0,0,.2);min-width:260px;font-size:12px' : ''}">
        ${row('none', 'Article has no image', BADGE_COLORS.none)}
        ${row('small', `Image narrower than ${CONFIG.minImageWidth}px`, BADGE_COLORS.small)}
        ${row('ok', `Has an image (≥ ${CONFIG.minImageWidth}px wide)`, BADGE_COLORS.ok)}
        ${row('missing', 'No article (or no taxobox)', BADGE_COLORS.missing)}
        <label style="display:flex;gap:6px;align-items:center;margin-top:6px" title="For searches checked observation by observation (over ${WM_MAX_TAXA.toLocaleString('en-US')} species): skip the results before this one. Remembered for this search.">Start at result #
          <input data-bfs type="number" min="1" step="1000" value="${wmSkip() + 1}" style="width:90px;padding:2px 4px;border:1px solid #a2a9b1;border-radius:2px;font:12px sans-serif"></label>
        <label style="display:flex;gap:6px;align-items:center;margin-top:6px">Minimum width
          <input data-bfw type="number" min="1" step="50" value="${CONFIG.minImageWidth}" style="width:70px;padding:2px 4px;border:1px solid #a2a9b1;border-radius:2px;font:12px sans-serif"> px</label>
        <div style="color:#54595d;margin-top:6px;max-width:240px">Shows only observations with CC0, CC-BY or CC-BY-SA photos whose taxon matches the ticked statuses. Uses the search filters on this page.</div>
      </div>` : ''}`;
    filterBox.querySelector('[data-bfh]').onclick = () => { filterOpen = !filterOpen; updateFilterBox(); };
    filterBox.querySelector('[data-wmt]').onchange = e => {
      wikiMode = e.target.checked;
      try { localStorage.setItem(WM_KEY, wikiMode ? '1' : '0'); } catch (err) {}
      writeWmUrl();
      if (wikiMode) wmTick(); else stopWm();
      updateFilterBox();
    };
    filterBox.querySelectorAll('[data-bf]').forEach(cb => { cb.onchange = () => {
      badgeFilter[cb.dataset.bf] = cb.checked;
      try { localStorage.setItem(FILTER_KEY, JSON.stringify(badgeFilter)); } catch (e) {}
      writeWmUrl();
      wmTick();
    }; });
    const sk = filterBox.querySelector('[data-bfs]');
    if (sk) sk.onchange = () => { const v = parseInt(sk.value, 10); if (v >= 1) { setWmSkip(v - 1); writeWmUrl(); wmTick(); } };
    const w = filterBox.querySelector('[data-bfw]');
    if (w) w.onchange = () => {
      const v = parseInt(w.value, 10);
      if (!(v > 0)) return;
      setMinWidth(v);
      writeWmUrl();
      wmTick();
      updateFilterBox();
    };
  }

  // Beside the view buttons: in the flow if they are, else positioned next to them in the same container.
  function placeCtrl(tg) {
    if (!tg || !filterBox?.dataset.inline) return;
    const pos = getComputedStyle(tg).position;
    if (pos === 'absolute' || pos === 'fixed') {
      filterBox.style.position = pos;
      filterBox.style.margin = '0';
      filterBox.style.left = (tg.offsetLeft + tg.offsetWidth + 10) + 'px';
      filterBox.style.top = tg.offsetTop + 'px';
    } else {
      filterBox.style.position = 'relative';
      filterBox.style.left = filterBox.style.top = '';
      filterBox.style.marginLeft = '10px';
    }
  }

  // Re-run when the search (URL), the statuses or the width change; Angular updates the URL without reloading.
  function wmTick() {
    if (!isSearchPage()) { stopWm(); updateFilterBox(); return; }
    const before = JSON.stringify([wikiMode, badgeFilter, CONFIG.minImageWidth]);
    readWmUrl();
    if (filterBox?.isConnected && JSON.stringify([wikiMode, badgeFilter, CONFIG.minImageWidth]) !== before) updateFilterBox();
    // placeCtrl flushes style and layout, so it is not run on every tick; updateFilterBox calls it
    // directly whenever the box is rebuilt, and a resize listener covers window changes.
    if (!filterBox?.isConnected || (!filterBox.dataset.inline && viewToggle())) updateFilterBox();
    else if (++wmTickN % 5 === 0) placeCtrl(viewToggle());
    if (!wikiMode) return;
    if (!wmMount()) return;            // grid view not rendered yet (or map/list view): try again on the next tick
    wmRun();
  }
  let wmTickN = 0;
  function startWikiMode() {
    if (!CONFIG.badgeFilter) return;
    setInterval(wmTick, 700);
    addEventListener('resize', () => placeCtrl(viewToggle()));
    wmTick();
  }

  const badgePending = new Set();
  async function runBadges() {
    const ids = [...cardsByObs().keys()].filter(id => !badgeState.has(id) && !badgeState.has(+id) && !badgePending.has(id));
    paintBadges();
    for (let k = 0; k < ids.length; k += 100) {
      const chunk = ids.slice(k, k + 100);
      chunk.forEach(id => badgePending.add(id));
      try {
        const r = await request('GET', `https://api.inaturalist.org/v1/observations?id=${chunk.join(',')}&per_page=200`);
        for (const o of r.results) if (!obsCache.has(String(o.id))) obsCache.set(String(o.id), Promise.resolve(trimObs(o)));   // popups open instantly
        capMap(obsCache, CACHE_CAP.obs);
        await computeBadges(r.results.map(o => ({ ...o, id: String(o.id) })));
      } catch (e) {
        log('badges failed', e);
      } finally {
        chunk.forEach(id => badgePending.delete(id));
      }
    }
  }

  // Recompute after an edit or undo: the given observations plus every card showing the same article.
  async function badgeRefresh(obsIds) {
    if (!CONFIG.badges) return;
    const articles = new Set(obsIds.map(id => badgeState.get(String(id))?.article).filter(Boolean));
    const ids = new Set(obsIds.map(String));
    for (const [id, st] of badgeState) if (articles.has(st.article)) ids.add(String(id));
    const list = (await Promise.all([...ids].map(id => obsCache.get(id)?.catch(() => null)))).filter(Boolean).map(o => ({ ...o, id: String(o.id) }));
    if (list.length) await computeBadges(list, true).catch(e => log('badge refresh failed', e));
  }

  function startBadges() {
    let timer = null;
    const scan = () => { clearTimeout(timer); timer = setTimeout(runBadges, 600); };
    new MutationObserver(muts => {
      // Changes made by the script itself (badges, panels, the Wikipedia-mode box) don't trigger a rescan. The mutation target
      // is checked too: nodes removed from a panel are detached, so their own ancestry no longer shows where they were.
      const ours = muts.every(m => m.target.closest?.('[data-inat-infobox-panel], [data-wmg]')
        || [...m.addedNodes, ...m.removedNodes].every(n => n.nodeType !== 1 || n.dataset?.inatBadge || n.closest?.('[data-inat-infobox-panel]') || n.dataset?.inatInfoboxPanel));
      if (!ours) scan();
    }).observe(document.body, { childList: true, subtree: true });
    scan();
  }

  // ---------- iNaturalist: "Wikimedia-compatible only" search filter ----------
  // Adds a checkbox under Photo Licensing in the search filters. Ticking it reloads the search with
  // photo_license=cc0,cc-by,cc-by-sa (the API treats the list as "any of these").
  const WM_LICENSES = ['cc0', 'cc-by', 'cc-by-sa'];
  function licenseFilter() {
    const isOn = () => {
      const v = (new URLSearchParams(location.search).get('photo_license') || '').toLowerCase();
      return v.split(',').map(x => x.trim()).filter(Boolean).sort().join(',') === [...WM_LICENSES].sort().join(',');
    };
    const inject = () => {
      const sel = document.querySelector('select[ng-model="params.photo_license"]');
      if (!sel || sel.parentElement.querySelector('[data-wm-license]')) return;
      const lab = document.createElement('label');
      lab.dataset.wmLicense = '1';
      lab.style.cssText = 'display:flex;gap:6px;align-items:center;margin:6px 0 0;font-weight:normal;cursor:pointer';
      lab.innerHTML = '<input type="checkbox" style="margin:0"> Wikimedia-compatible only (CC0, CC-BY, CC-BY-SA)';
      const cb = lab.querySelector('input');
      cb.checked = isOn();
      if (cb.checked) {
        lab.classList.add('filter-changed');
        sel.disabled = true;
        sel.title = 'Showing Wikimedia-compatible licenses only. Untick the box below to choose another license.';
      }
      cb.onchange = () => {
        const u = new URL(location.href);
        if (cb.checked) u.searchParams.set('photo_license', WM_LICENSES.join(','));
        else u.searchParams.delete('photo_license');
        u.searchParams.delete('page');
        location.assign(u.toString().replace(/%2C/gi, ','));
      };
      sel.after(lab);
    };
    new MutationObserver(inject).observe(document.body, { childList: true, subtree: true });
    inject();
  }

  // ---------- iNaturalist: hover popups ----------
  function hoverPopups() {
    let pop = null, popId = null, pendingId = null, showTimer = null, hideTimer = null, popRO = null;
    let lastX = -1, lastY = -1;
    const close = () => { clearTimeout(hideTimer); hideTimer = null; popRO?.disconnect(); popRO = null; pop?.remove(); pop = null; popId = null; };
    const scheduleHide = () => { if (pop && !hideTimer) hideTimer = setTimeout(close, CONFIG.hideDelayMs); };
    const cancelHide = () => { clearTimeout(hideTimer); hideTimer = null; };

    const open = (id, anchor) => {
      close();
      popId = id;
      pop = document.createElement('div');
      pop.dataset.inatInfoboxPanel = '1';
      pop.style.cssText = 'position:fixed;width:380px;max-height:calc(100vh - 16px);overflow:hidden;display:flex;flex-direction:column;z-index:10001;'
        + 'background:#fff;color:#202122;border:1px solid #a2a9b1;border-radius:4px;box-shadow:0 2px 10px rgba(0,0,0,.3);'
        + 'font:13px/1.4 sans-serif;';
      pop.innerHTML = `<div style="display:flex;justify-content:space-between;align-items:center;padding:6px 10px;background:#eaecf0;font-weight:bold">
        <a href="https://www.inaturalist.org/observations/${id}" target="_blank">Observation ${id}</a>
        <span data-x style="cursor:pointer;padding:0 4px">×</span></div>
        <div data-b style="${PANEL_BODY_CSS}">Loading…</div>`;
      document.body.append(pop);
      pop.querySelector('[data-x]').onclick = close;

      const card = anchor.closest('.thumbnail, .ObservationsGridCell, .observation, tr, li') || anchor;
      const thisPop = pop;
      const place = () => {
        if (pop !== thisPop) return;
        const r = card.getBoundingClientRect(), w = pop.offsetWidth, h = pop.offsetHeight;
        let left = r.right + 8;
        if (left + w > innerWidth - 8) left = r.left - w - 8;
        if (left < 8) left = Math.max(8, innerWidth - w - 8);
        const top = Math.min(Math.max(8, r.top), Math.max(8, innerHeight - h - 8));
        pop.style.left = left + 'px';
        pop.style.top = top + 'px';
      };
      place();
      popRO = new ResizeObserver(place);
      popRO.observe(pop);
      const body = pop.querySelector('[data-b]');
      loadPanel(id, body).catch(e => { body.textContent = 'Error: ' + (e.message || e); log(e); });
    };

    // Decide from whatever is under the cursor: keep the popup only while the cursor is on it or on its card link.
    const evaluate = t => {
      if (!(t instanceof Element)) t = null;
      if (pop && t && pop.contains(t)) { clearTimeout(showTimer); pendingId = null; cancelHide(); return; }
      const a = t?.closest('a[href]');
      const id = a && !a.closest('[data-inat-infobox-panel]') && (a.getAttribute('href').match(OBS_LINK_RE) || [])[1];
      const here = location.pathname.match(/^\/observations\/(\d+)/)?.[1];
      if (id && id !== here) {
        if (id === popId) { clearTimeout(showTimer); pendingId = null; cancelHide(); return; }
        if (id !== pendingId) {
          clearTimeout(showTimer);
          pendingId = id;
          showTimer = setTimeout(() => { pendingId = null; open(id, a); }, CONFIG.hoverDelayMs);
        }
      } else {
        clearTimeout(showTimer);
        pendingId = null;
      }
      scheduleHide();
    };

    // Both of these used to run on every event: evaluate() walks up the tree with closest(), and the
    // scroll one calls elementFromPoint, which forces a layout flush. Coalesced to one run per frame.
    // A scroll in the same frame wins, since the element under a still cursor is what changed.
    let moveRaf = 0, pendingTarget = null, scrollPending = false;
    const flushHover = () => {
      moveRaf = 0;
      if (scrollPending) { scrollPending = false; pendingTarget = lastX >= 0 ? document.elementFromPoint(lastX, lastY) : null; }
      evaluate(pendingTarget);
    };
    const queueHover = () => { if (!moveRaf) moveRaf = requestAnimationFrame(flushHover); };
    document.addEventListener('mousemove', e => { lastX = e.clientX; lastY = e.clientY; pendingTarget = e.target; queueHover(); }, true);
    // Content scrolling under a still cursor.
    addEventListener('scroll', () => { if (lastX >= 0) { scrollPending = true; queueHover(); } }, true);
    // Cursor left the window.
    document.addEventListener('mouseout', e => { if (!e.relatedTarget) evaluate(null); }, true);
    addEventListener('blur', () => { clearTimeout(showTimer); pendingId = null; close(); });
    document.addEventListener('keydown', e => { if (e.key === 'Escape') close(); });
  }

  // Panel body: a column whose top part (article, infobox, arrangement, options) and photo grid scroll separately.
  const PANEL_BODY_CSS = 'padding:10px 10px 0;flex:1 1 auto;min-height:0;display:flex;flex-direction:column;overflow:hidden;';
  function buildPanel(obsId) {
    const el = document.createElement('div');
    el.dataset.inatInfoboxPanel = '1';
    el.style.cssText = 'position:fixed;right:12px;bottom:12px;width:380px;max-height:calc(100vh - 70px);overflow:hidden;display:flex;flex-direction:column;z-index:10000;'
      + 'background:#fff;color:#202122;border:1px solid #a2a9b1;border-radius:4px;box-shadow:0 2px 10px rgba(0,0,0,.25);'
      + 'font:13px/1.4 sans-serif;';
    el.innerHTML = `<div data-h style="display:flex;justify-content:space-between;align-items:center;padding:6px 10px;background:#eaecf0;cursor:pointer;font-weight:bold">
      <span>Wikipedia infobox</span><span data-t>${CONFIG.panelCollapsed ? '+' : '−'}</span></div>
      <div data-b style="${PANEL_BODY_CSS}${CONFIG.panelCollapsed ? 'display:none' : ''}">Loading…</div>`;
    document.body.append(el);
    const head = el.querySelector('[data-h]'), body = el.querySelector('[data-b]'), tog = el.querySelector('[data-t]');
    head.onclick = () => {
      const hide = body.style.display !== 'none';
      body.style.display = hide ? 'none' : 'flex';
      tog.textContent = hide ? '+' : '−';
    };
    loadPanel(obsId, body).catch(e => { body.textContent = 'Error: ' + (e.message || e); log(e); });
    return el;
  }

  // ---------- background jobs ----------
  const jobState = new Map();          // photo id → 'running' | 'done' | 'error'
  const articleLocks = new Map();      // article title → promise chain (one edit per article at a time)
  function withLock(key, fn) {
    const prev = articleLocks.get(key) || Promise.resolve();
    const next = prev.catch(() => {}).then(fn);
    articleLocks.set(key, next);
    // Once this link settles, drop the key unless another caller has already chained onto it. The map then
    // holds only edits still in flight, instead of one entry per article title for the life of the tab.
    // (A size cap would be wrong here: evicting a live lock lets two edits to one article run at once.)
    next.catch(() => {}).then(() => { if (articleLocks.get(key) === next) articleLocks.delete(key); });
    return next;
  }

  // Status cards. Running jobs always show; finished cards tuck away after a few seconds (not while hovered)
  // and stay available for this page view behind the "Show earlier updates" toggle at the very bottom.
  let tray = null, trayList = null, trayToggle = null, showAllToasts = false;
  function updateTrayToggle() {
    const hidden = trayList.querySelectorAll(':scope > [data-tucked]').length;
    trayToggle.style.display = hidden || showAllToasts ? '' : 'none';
    trayToggle.textContent = showAllToasts ? 'Hide earlier updates' : `Show ${hidden} earlier update${hidden === 1 ? '' : 's'}`;
    for (const el of trayList.children) el.style.display = el.dataset.tucked && !showAllToasts ? 'none' : 'flex';
    trayList.style.maxHeight = showAllToasts ? '70vh' : '';
    trayList.style.overflowY = showAllToasts ? 'auto' : '';
  }
  function jobToast(label, img) {
    if (!tray || !tray.isConnected) {
      tray = document.createElement('div');
      tray.dataset.inatInfoboxPanel = '1';
      tray.style.cssText = 'position:fixed;left:12px;bottom:12px;z-index:10002;display:flex;flex-direction:column;gap:6px;width:320px;font:12px/1.35 sans-serif;';
      trayList = document.createElement('div');
      trayList.style.cssText = 'display:flex;flex-direction:column;gap:6px';
      trayToggle = document.createElement('button');
      trayToggle.style.cssText = 'align-self:flex-start;padding:3px 10px;border:1px solid #a2a9b1;border-radius:12px;background:#fff;color:#36c;cursor:pointer;font:12px sans-serif;box-shadow:0 1px 3px rgba(0,0,0,.2)';
      trayToggle.onclick = () => { showAllToasts = !showAllToasts; updateTrayToggle(); };
      tray.append(trayList, trayToggle);
      document.body.append(tray);
      updateTrayToggle();
    }
    const el = document.createElement('div');
    el.style.cssText = 'display:flex;gap:8px;align-items:flex-start;background:#fff;color:#202122;border:1px solid #36c;'
      + 'border-left-width:4px;border-radius:3px;padding:6px;box-shadow:0 1px 5px rgba(0,0,0,.25);';
    el.innerHTML = `<img src="${esc(img)}" style="width:40px;height:40px;object-fit:cover;flex:none">
      <div style="flex:1;min-width:0;word-break:break-word"><b>${esc(label)}</b><div data-m>Starting…</div></div>
      <span data-x style="cursor:pointer;padding:0 4px">×</span>`;
    trayList.append(el);
    // Keep at most 50 cards per page view.
    while (trayList.children.length > 50) trayList.firstElementChild.remove();
    const m = el.querySelector('[data-m]');
    el.querySelector('[data-x]').onclick = () => { el.remove(); updateTrayToggle(); };
    let hovered = false, finished = false, timer = null, delay = 0;
    const tuck = () => { if (!hovered && el.isConnected) { el.dataset.tucked = '1'; updateTrayToggle(); } };
    const schedule = () => { clearTimeout(timer); timer = setTimeout(tuck, delay); };
    el.onmouseenter = () => { hovered = true; clearTimeout(timer); };
    el.onmouseleave = () => { hovered = false; if (finished && !el.dataset.tucked) schedule(); };
    updateTrayToggle();
    return {
      set(html) { m.innerHTML = html; },
      done(html, ok, actions = []) {
        m.innerHTML = html;
        for (const [label, fn] of actions) {
          const b = document.createElement('a');
          b.href = '#'; b.textContent = label; b.style.cssText = 'display:inline-block;margin-top:3px;margin-right:10px;font-weight:bold';
          b.onclick = async e => { e.preventDefault(); b.textContent = label + '…'; try { b.replaceWith(await fn()); } catch (err) { b.textContent = label + ' failed: ' + (err.message || err); } };
          m.append(document.createElement('br'), b);
        }
        el.style.borderColor = ok ? '#14866d' : '#d33';
        finished = true;
        delay = (ok ? CONFIG.toastSeconds : CONFIG.errorToastSeconds) * 1000;
        if (!hovered) schedule();
      },
    };
  }

  const openPanels = new Map();        // obs id → Set of refresh functions for panels currently shown
  // A refresh function keeps its panel's DOM node alive through its closure, so entries whose panel has left
  // the page are dropped: lazily, when a refresh finds its own body detached, and by sweepPanels() whenever a
  // panel registers. Without this, every panel opened in the page's lifetime stayed in memory with its
  // detached subtree. A size cap would be the wrong fix: it would stop live panels from updating.
  function dropPanel(obsId, refresh) {
    const set = openPanels.get(obsId);
    if (!set) return;
    set.delete(refresh);
    if (!set.size) openPanels.delete(obsId);
  }
  function sweepPanels() {
    for (const [id, set] of openPanels) {
      for (const f of set) if (f.body && !f.body.isConnected) set.delete(f);
      if (!set.size) openPanels.delete(id);
    }
  }
  function refreshPanels(obsId, html) {
    for (const f of openPanels.get(obsId) || []) f(html);
  }

  const obsCache = new Map(), artCache = new Map();
  const ART_TTL = 120000;
  async function cachedArticle(title, fresh) {
    const c = artCache.get(title);
    if (!fresh && c && Date.now() - c.t < ART_TTL) return c.art;
    const art = await loadArticle(title);
    artCache.set(title, { art, t: Date.now() });
    if (art.title !== title) artCache.set(art.title, { art, t: Date.now() });
    capMap(artCache, CACHE_CAP.art);
    return art;
  }

  // ---------- caption defaults ----------
  const INFRA = { subspecies: '', variety: 'var.', form: 'f.' };
  // ''Genus species'', ''Genus species subspecies'', ''Genus species'' var. ''x''; ranks above genus unitalicized.
  function taxonWiki(t) {
    const w = t.name.split(' ');
    if (INFRA[t.rank]) return `''${w.slice(0, 2).join(' ')}'' ${INFRA[t.rank]} ''${w.slice(2).join(' ')}''`;
    return (t.rank_level ?? 99) <= 20 ? `''${t.name}''` : t.name;
  }
  // Caption pieces from iNaturalist's annotations (ids per its controlled terms: 1 Life Stage, 9 Sex, 17 Alive or
  // Dead) and a "Host…" observation field.
  const LIFE_STAGE = { 3: 'teneral adult', 4: 'pupa', 5: 'nymph', 6: 'larva', 7: 'egg', 8: 'juvenile', 16: 'subimago' };   // 2 Adult: left out
  const SEX = { 10: 'female', 11: 'male' };
  // Evidence of Presence (term 22). Ids 23–29 are documented; the values added later (Hair, Egg, Construction,
  // Leafmine) are matched by label from iNaturalist's list of controlled terms, fetched once a month.
  const EVIDENCE_IDS = { 23: 'Feather', 24: 'Organism', 25: 'Scat', 26: 'Track', 27: 'Bone', 28: 'Molt', 29: 'Gall' };
  const EVIDENCE_TEXT = { Feather: 'Feather of', Hair: 'Hair of', Bone: 'Bones of', Molt: 'Molt of', Egg: 'Egg of', Scat: 'Scat of',
    Track: 'Tracks of', Construction: 'Structure made by', Gall: 'Gall caused by', Leafmine: 'Leaf mine of' };
  const TERMS_KEY = 'inatInfobox.controlledTerms';
  function evidenceLabel(id) {
    if (EVIDENCE_IDS[id]) return EVIDENCE_IDS[id];
    try { return JSON.parse(localStorage.getItem(TERMS_KEY) || '{}').ev?.[id] || ''; } catch (e) { return ''; }
  }
  async function loadControlledTerms() {
    try { const c = JSON.parse(localStorage.getItem(TERMS_KEY) || 'null'); if (c && c.v === 2 && Date.now() - c.t < 30 * 864e5) return; } catch (e) {}
    const r = await request('GET', 'https://api.inaturalist.org/v1/controlled_terms', { priority: 'low' });
    const ev = {}, ph = {};
    for (const t of r.results || []) {
      if (t.id === 22 || /evidence of presence/i.test(t.label || '')) for (const v of t.values || []) ev[v.id] = v.label;
      if (/flowers and fruits|plant phenology/i.test(t.label || '')) for (const v of t.values || []) ph[v.id] = v.label;
    }
    try { localStorage.setItem(TERMS_KEY, JSON.stringify({ v: 2, t: Date.now(), ev, ph })); } catch (e) {}
  }
  // Flowers and Fruits (formerly Plant Phenology), matched by its value labels from the same list: "in flower",
  // "in fruit", "in bud"; "no flowers or fruits" adds nothing.
  function phenologyText(an) {
    let ph = {};
    try { ph = JSON.parse(localStorage.getItem(TERMS_KEY) || '{}').ph || {}; } catch (e) {}
    const labels = an.map(x => ph[x.v]).filter(Boolean).filter(l => !/^no\b/i.test(l));
    const fl = labels.some(l => /flower/i.test(l) && !/bud/i.test(l)), fr = labels.some(l => /fruit|seed/i.test(l)), bu = labels.some(l => /bud/i.test(l));
    return fl && fr ? 'in flower and fruit' : fl ? 'in flower' : fr ? 'in fruit' : bu ? 'in bud' : '';
  }
  function obsTraits(obs) {
    const an = obs.annotations || [], val = id => an.find(x => x.a === id)?.v;
    const h = (obs.ofvs || [])[0];
    const host = h ? (h.taxon?.name ? hostWiki(h) : /^\d+$/.test(String(h.value)) ? '' : String(h.value)) : '';
    // Evidence: used only when the organism itself isn't marked as shown (a bird on its nest stays a bird).
    const evs = an.filter(x => x.a === 22).map(x => evidenceLabel(x.v)).filter(Boolean);
    const evidence = evs.includes('Organism') ? '' : evs.find(l => EVIDENCE_TEXT[l]) || '';
    return { sex: SEX[val(9)] || '', stage: LIFE_STAGE[val(1)] || '', dead: val(17) === 19, host, evidence, pheno: phenologyText(an) };
  }
  const upFirst = t => t.replace(/^[a-z]/, c => c.toUpperCase());
  // mode: null (from the annotations), 'dead' (D), 'mating' (M), 'larva' (L) or 'damage' (G). Without a place, the plain caption is
  // left empty (except below species); the D/M/L captions are kept, since you asked for them.
  // Common names for young stages in some groups. Each group's iNaturalist id is looked up by name once and kept
  // (Lepidoptera 47157 and Papilionoidea 47224 are known); until then the plain word is used.
  const YOUNG_WORDS = [
    { group: 'Lepidoptera', rank: 'order', id: 47157, larva: 'caterpillar' },
    { group: 'Anura', rank: 'order', larva: 'tadpole' },
    { group: 'Scarabaeoidea', rank: 'superfamily', larva: 'grub' },
    { group: 'Cyclorrhapha', larva: 'maggot' },
    { group: 'Papilionoidea', rank: 'superfamily', id: 47224, pupa: 'chrysalis' },
  ];
  const GROUP_IDS_KEY = 'inatInfobox.groupIds';
  const groupId = g => { try { return g.id || JSON.parse(localStorage.getItem(GROUP_IDS_KEY) || '{}')[g.group] || null; } catch (e) { return g.id || null; } };
  async function resolveGroupIds() {
    let known = {};
    try { known = JSON.parse(localStorage.getItem(GROUP_IDS_KEY) || '{}'); } catch (e) {}
    for (const g of YOUNG_WORDS) {
      if (g.id || known[g.group] !== undefined) continue;   // found, or looked up and not there (0)
      const r = await request('GET', `https://api.inaturalist.org/v1/taxa?q=${encodeURIComponent(g.group)}${g.rank ? '&rank=' + g.rank : ''}&per_page=10`, { priority: 'low' });
      const hit = (r.results || []).find(t => t.name === g.group && t.is_active !== false);
      known[g.group] = hit ? hit.id : 0;
    }
    try { localStorage.setItem(GROUP_IDS_KEY, JSON.stringify(known)); } catch (e) {}
  }
  const inGroup = (t, id) => !!t && !!id && (t.id === id || (t.ancestor_ids || []).includes(id));
  function youngWord(stage, ...taxa) {
    for (const g of YOUNG_WORDS) if (g[stage] && taxa.some(t => inGroup(t, groupId(g)))) return g[stage];
    return stage;
  }
  function buildCaption(obs, taxon, place, mode) {
    const tr = obsTraits(obs), name = taxon ? taxonWiki(taxon) : '';
    const larva = youngWord('larva', taxon, obs.taxon);
    if (tr.stage === 'larva') tr.stage = larva;
    if (tr.stage === 'pupa') tr.stage = youngWord('pupa', taxon, obs.taxon);
    const on = tr.host ? ` on ${tr.host}` : '', at = place ? ` in ${place}` : '';
    if (mode === 'dead') return `Deceased ${[tr.sex, tr.stage].filter(Boolean).join(' ') || 'individual'}${on}${at}`;
    if (mode === 'larva') return upFirst(`${tr.sex ? tr.sex + ' ' : ''}${larva}${on}${at}`);
    if (mode === 'mating') return `${name || 'Pair'} mating${on}${at}`;
    if (mode === 'damage') return `Damage caused by ${name || 'an animal'}${on}${at}`;
    if (!place) return taxon && taxon.rank_level < 10 ? name : '';
    if (tr.evidence && name) return `${EVIDENCE_TEXT[tr.evidence]} ${name}${on}${at}`;
    const pre = [tr.dead ? 'deceased' : '', tr.sex].filter(Boolean).join(' ');
    return upFirst(`${pre ? pre + ' ' : ''}${name}${tr.stage ? ' ' + tr.stage : ''}${tr.pheno ? ' ' + tr.pheno : ''}${on}${at}`);
  }
  const placeCache = new Map();
  // A host taxon is linked when English Wikipedia has a page (or redirect) under its name that isn't a
  // disambiguation page: ''[[Quercus robur]]''. Checked while the place is looked up (one request, kept per name).
  const hostPages = new Map();
  function hostWiki(h) {
    const w = taxonWiki(h.taxon);
    // ''[[Phragmites australis]]''; [[Poaceae]]; a piped link only where the name is italicized in parts (var., f.).
    const n = h.taxon.name;
    return !h.linked ? w : w === n ? `[[${n}]]` : w === `''${n}''` ? `''[[${n}]]''` : `[[${n}|${w}]]`;
  }
  function hostCheck(obs) {
    const h = (obs.ofvs || [])[0], name = h?.taxon?.name;
    if (!name || h.linked !== undefined) return Promise.resolve();
    if (!hostPages.has(name)) {
      hostPages.set(name, en.get({ action: 'query', titles: name, redirects: 1, prop: 'pageprops', ppprop: 'disambiguation' })
        .then(r => { const pg = r.query?.pages?.[0]; return !!pg && !pg.missing && !pg.invalid && !('disambiguation' in (pg.pageprops || {})); })
        .catch(e => { hostPages.delete(name); log('host page lookup failed', e); return false; }));
      capMap(hostPages, 2000);
    }
    return hostPages.get(name).then(ok => { h.linked = ok; });
  }
  async function placeText(obs, priority) {
    const [pl] = await Promise.all([placeTextOnly(obs, priority), hostCheck(obs)]);
    return pl;
  }
  async function placeTextOnly(obs, priority) {
    if (typeof obs._place === 'string') return obs._place;     // saved with a queue card
    const ids = obs.place_ids || [];
    if (!ids.length) return '';
    const key = ids.join(',');
    if (!placeCache.has(key)) {
      placeCache.set(key, request('GET', `https://api.inaturalist.org/v1/places/${key}`, { priority }).then(r => {
        const by = lvl => r.results.find(p => p.admin_level === lvl)?.name;
        return linkPlace(by(10), by(0));
      }).catch(e => { placeCache.delete(key); log('place lookup failed', e); return ''; }));
      capMap(placeCache, CACHE_CAP.place);
    }
    return placeCache.get(key);
  }

  // "[[Texas]], United States" / "[[Georgia (U.S. state)|Georgia]], United States"; plain name if no confident match.
  const SUBDIVISION_RE = /\b(states?|provinces?|regions?|territory|territories|departments?|prefectures?|oblasts?|krais?|cantons?|governorates?|federal subject|voivodeships?|autonomous community|emirates?)\b/i;
  const SETTLEMENT_RE = /\b(city|cities|town|capital|village|municipality|borough|metropolis|neighbou?rhood)\b/i;
  const isSubdivision = desc => {
    const d = (desc || '').replace(/United States|United Arab Emirates|Federated States of Micronesia|States of Jersey/gi, '');
    return SUBDIVISION_RE.test(d) && !SETTLEMENT_RE.test(d);
  };
  // City-states and territories whose top-level divisions (Singapore's "East", Hong Kong's "Central and Western") read
  // as fragments: the country alone.
  const NO_SUBDIVISION = /^(Singapore|Hong Kong|Macau|Macao|Monaco|Vatican City|Holy See|San Marino|Liechtenstein|Andorra|Malta|Bahrain|Gibraltar|Bermuda|Luxembourg)$/i;
  const GENERIC_PLACE = /^(north|south|east|west|central|centre|center|centrale|nord|sud|est|ouest|northern|southern|eastern|western|capital|middle|mid|upper|lower|far)([- ]?(north|south|east|west|nord|sud|est|ouest|central|centre|centrale|northern|southern|eastern|western))?$/i;
  // iNaturalist's subdivision names that differ from Wikipedia's (its China states are GADM names such as
  // "Nei Mongol", "Xinjiang Uygur", "Ningxia Hui"; India's include older spellings). Tried first, still checked.
  const PLACE_ALIASES = {
    China: { 'Nei Mongol': 'Inner Mongolia', 'Xinjiang Uygur': 'Xinjiang', 'Ningxia Hui': 'Ningxia', 'Xizang': 'Tibet Autonomous Region', 'Guangxi Zhuang': 'Guangxi' },
    India: { 'Orissa': 'Odisha', 'Uttaranchal': 'Uttarakhand', 'Pondicherry': 'Puducherry', 'NCT of Delhi': 'Delhi', 'Andaman and Nicobar': 'Andaman and Nicobar Islands',
      'Dadra and Nagar Haveli': 'Dadra and Nagar Haveli and Daman and Diu', 'Daman and Diu': 'Dadra and Nagar Haveli and Daman and Diu' },
  };
  // Cities that are first-level divisions of their country (described as cities or municipalities on Wikipedia).
  const CITY_DIVISIONS = new Set(['Beijing', 'Shanghai', 'Tianjin', 'Chongqing', 'Delhi', 'Chandigarh']);
  async function linkPlace(state, country) {
    if (!state || (country && NO_SUBDIVISION.test(country))) return country || '';
    // US states stand on their own ("in [[Texas]]"); elsewhere the country follows.
    const tail = country && !/^United States( of America)?$/.test(country) ? `, ${country}` : '';
    // Explicitly qualified titles first: "Name, Country" can redirect to a city of the same name.
    const alias = PLACE_ALIASES[country]?.[state];
    const cands = [...(alias ? [alias] : []), `${state} (state)`, `${state} (U.S. state)`, `${state} (province)`, ...(country === 'India' ? [`${state} (union territory)`] : []),
      `${state}, ${country}`, state].filter(c => !c.endsWith(', undefined'));
    try {
      const r = await en.get({ action: 'query', titles: cands.join('|'), redirects: 1, prop: 'pageprops|description', ppprop: 'disambiguation' });
      const q = r.query, map = t => {
        for (const n of q.normalized || []) if (n.from === t) t = n.to;
        for (const n of q.redirects || []) if (n.from === t) t = n.to;
        return t;
      };
      for (const c of cands) {
        const page = q.pages.find(pg => pg.title === map(c));
        if (!page || page.missing || page.pageprops?.disambiguation !== undefined) continue;
        if (!isSubdivision(page.description) && !(CITY_DIVISIONS.has(page.title) && /^(China|India)$/.test(country || ''))) continue;
        // The article has to be about a division of this country: "North-West (province)" or "Central (province)" can
        // lead to another country's province.
        const desc = page.description || '';
        const sameCountry = !country || page.title.includes(country) || desc.toLowerCase().includes(country.toLowerCase())
          || (/^United States( of America)?$/.test(country) && /\bU\.\s?S\.|United States|American/.test(desc));
        if (!sameCountry) continue;
        // Shown as the article's own name without its qualifier ("Eastern Province, Zambia" → Eastern Province,
        // "Georgia (U.S. state)" → Georgia): fuller than iNaturalist's short forms ("Eastern", "Rivers").
        const label = page.title.replace(/ \([^)]*\)$/, '').replace(country ? new RegExp(`, ${country.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}$`) : /$^/, '');
        if (GENERIC_PLACE.test(label)) break;          // still just a direction ("Nord", "Central"): the country alone
        // The country is left off when the subdivision's name already contains it ("Western Australia",
        // "Australian Capital Territory", "Mexico City").
        const named = country && new RegExp(`\\b${country.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}`, 'i').test(label);
        return (page.title === label ? `[[${label}]]` : `[[${page.title}|${label}]]`) + (named ? '' : tail);
      }
    } catch (e) {
      log('place link lookup failed', e);
    }
    // No confident article for the subdivision: the country alone, rather than a bare name that may not stand on its own.
    return tail ? country : state;
  }

  const wikiToHtml = s => esc(s).replace(/''(.*?)''/g, '<i>$1</i>')
    .replace(/\[\[(?:[^\]|]*\|)?([^\]]*)\]\]/g, '<u>$1</u>');
  // Commons description: point article links at English Wikipedia.
  const commonsDescription = cap => cap.replace(/\[\[(?!:)([^\]|]+)(?:\|([^\]]*))?\]\]/g, (m, t, label) => `[[:en:${t}|${label ?? t}]]`);

  // ---------- rendered preview of the image parameter ----------
  const previewCache = new Map();
  function renderWikitext(title, text) {
    const key = title + '\n' + text;
    if (!previewCache.has(key)) {
      previewCache.set(key, en.post({
        action: 'parse', title, text, prop: 'text', contentmodel: 'wikitext', disablelimitreport: 1, disableeditsection: 1,
      }).then(r => r.parse.text).catch(e => { previewCache.delete(key); throw e; }));
      capMap(previewCache, CACHE_CAP.preview);
    }
    return previewCache.get(key);
  }
  const PREVIEW_CSS = `
    .wrap{display:inline-block;text-align:left;font:13px/1.4 sans-serif;color:#202122}
    .tright,.floatright,.tleft,.floatleft,.thumb{float:none!important;clear:none!important;margin:0 auto!important}
    .thumbinner{border:1px solid #c8ccd1;padding:3px;background:#f8f9fa;font-size:94%;text-align:center;overflow:hidden}
    .thumbcaption{text-align:left;padding:3px;font-size:94%}
    img{vertical-align:middle;border:0}
    a{color:#36c;text-decoration:none}
    img.inat-drop{outline:3px solid #36c;outline-offset:-3px;opacity:.75}`;
  // Mounts rendered HTML in a shadow root inside container, scaled to fit. Returns the shadow root.
  function mountHtml(container, html) {
    const host = document.createElement('div');
    const root = host.attachShadow({ mode: 'open' });
    root.innerHTML = `<style>${PREVIEW_CSS}</style><div class="wrap">${html}</div>`;
    root.querySelectorAll('a[href^="/"]').forEach(a => { a.href = 'https://en.wikipedia.org' + a.getAttribute('href'); a.target = '_blank'; });
    container.replaceChildren(host);
    const wrap = root.querySelector('.wrap');
    const fit = () => {
      wrap.style.zoom = 1;
      const w = wrap.scrollWidth, avail = container.clientWidth;
      if (w > avail && avail > 0) wrap.style.zoom = (avail / w).toFixed(3);
    };
    root.querySelectorAll('img').forEach(i => i.addEventListener('load', fit));
    requestAnimationFrame(fit);
    return root;
  }
  function fileOfImg(img) {
    const href = img.closest('a')?.getAttribute('href') || '';
    const m = href.match(/File:([^?#]+)/);
    if (m) return decodeURIComponent(m[1]).replace(/_/g, ' ');
    const s = (img.getAttribute('src') || '').match(/\/(?:thumb\/)?[0-9a-f]\/[0-9a-f]{2}\/([^/]+)/);
    return s ? decodeURIComponent(s[1]).replace(/_/g, ' ') : null;
  }

  // ---------- Wikidata: P18 on the item whose iNaturalist taxon ID (P3151) matches ----------
  const pref = key => ({
    get() { try { return localStorage.getItem(key) === '1'; } catch (e) { return false; } },
    set(v) { try { localStorage.setItem(key, v ? '1' : '0'); } catch (e) {} },
  });
  const wdPref = pref('inatInfobox.addToWikidata');
  const thankPref = pref('inatInfobox.thankObserver');   // off unless the user ticks it
  // The Wikipedia dialog keeps its own Wikidata setting: on until unticked.
  const wdWikiPref = {
    get() { try { return localStorage.getItem('inatInfobox.addToWikidataWiki') !== '0'; } catch (e) { return true; } },
    set(v) { try { localStorage.setItem('inatInfobox.addToWikidataWiki', v ? '1' : '0'); } catch (e) {} },
  };

  // ---------- activity log (this browser only) ----------
  const LOG_KEY = 'inatInfobox.log';
  const activity = {
    all() { try { return JSON.parse(localStorage.getItem(LOG_KEY) || '[]'); } catch (e) { return []; } },
    // The log comes first: if storage is full, the photo queue's saved check results are dropped to make room.
    save(list) {
      const data = JSON.stringify(list.slice(-1000));
      try { localStorage.setItem(LOG_KEY, data); }
      catch (e) {
        try { for (const k of Object.keys(localStorage)) if (k.startsWith('inatInfobox.queueCache')) localStorage.removeItem(k); localStorage.setItem(LOG_KEY, data); }
        catch (e2) { log('activity log not saved', e2); }
      }
    },
    add(e) { const l = this.all(); e.id = Date.now().toString(36) + Math.random().toString(36).slice(2, 6); e.t = new Date().toISOString(); l.push(e); this.save(l); return e.id; },
    update(id, patch) { const l = this.all(); const e = l.find(x => x.id === id); if (e) Object.assign(e, patch); this.save(l); return e; },
  };

  // Undo: revert the Wikipedia edit and remove the Wikidata image this job added. The Commons upload stays.
  async function undoEntry(id) {
    const e = activity.all().find(x => x.id === id);
    if (!e) throw new Error('log entry not found');
    if (e.undone) return 'Already undone.';
    const done = [];
    if (e.revid) {
      const token = await en.token();
      await en.post({ action: 'edit', title: e.article, undo: e.revid, token, assert: 'user', summary: `Undo: [[:File:${e.file}]] (iNaturalist observation ${e.obsId})`, _case: 'WP-UNDO' });
      artCache.delete(e.article);
      done.push('Wikipedia edit undone');
    }
    if (e.talkRevid) {
      const token = await en.token();
      await en.post({ action: 'edit', title: 'Talk:' + e.article, undo: e.talkRevid, token, assert: 'user', summary: 'Undo: restore photo request (image change undone)', _case: 'WP-TALK-UNDO' });
      done.push('talk-page request restored');
    }
    if (e.wdClaim) {
      const token = await wd.token();
      await wd.post({ action: 'wbremoveclaims', claim: e.wdClaim, token, assert: 'user', summary: 'Undo: image added from iNaturalist', _case: 'WD-UNDO' });
      done.push('Wikidata image removed');
    }
    activity.update(id, { undone: true });
    badgeRefresh([e.obsId]);
    return done.length ? done.join('; ') + '.' : 'Nothing to undo on Wikipedia or Wikidata (the Commons upload stays).';
  }

  // Remove the photo-request flags from Talk:<article> after the article got its first image. Returns { revid, removed } or null.
  async function clearTalkPhotoFlags(articleTitle, articleRevid) {
    const talk = 'Talk:' + articleTitle;
    const t = await loadArticle(talk);
    if (t.missing) return null;
    const { text, removed } = clearPhotoFlags(t.text);
    if (!removed.length) return null;
    const token = await en.token();
    const r = await en.post({
      action: 'edit', title: talk, text, token, assert: 'user', nocreate: 1, basetimestamp: t.baseTs, starttimestamp: t.curTs,
      summary: `Article now has an image ([[Special:Diff/${articleRevid}]]): removing ${[...new Set(removed)].join(', ')}`, _case: 'WP-TALK',
    });
    return { revid: r.edit.newrevid, removed: [...new Set(removed)] };
  }

  // Thank-you comment on the observation, from the user's logged-in iNaturalist session. Names only the article.
  async function thankObserver(obsId, articleTitle) {
    let tok;
    try { tok = await request('GET', 'https://www.inaturalist.org/users/api_token', { headers: { Accept: 'application/json' } }); } catch (e) { tok = null; }
    if (!tok?.api_token) throw new Error('not logged in to iNaturalist in this browser');
    const r = await request('POST', 'https://api.inaturalist.org/v1/comments', {
      json: { comment: { parent_type: 'Observation', parent_id: +obsId, body: CONFIG.thankMessage(articleTitle, enUrl(articleTitle)) } },
      headers: { Authorization: tok.api_token },
    });
    if (r.error || r.errors || !r.id) throw new Error(JSON.stringify(r.error || r.errors || r).slice(0, 160));
  }

  function openLog() {
    document.querySelector('[data-inat-log]')?.remove();
    const ov = document.createElement('div');
    ov.dataset.inatLog = '1';
    ov.dataset.inatInfoboxPanel = '1';
    ov.style.cssText = 'position:fixed;inset:6vh 4vw;z-index:10003;background:#fff;color:#202122;border:1px solid #a2a9b1;border-radius:6px;'
      + 'box-shadow:0 4px 24px rgba(0,0,0,.35);display:flex;flex-direction:column;font:13px/1.4 sans-serif';
    const a = (href, text) => `<a href="${esc(href)}" target="_blank">${esc(text)}</a>`;
    let clearArmed = false;
    const draw = () => {
      const list = activity.all().slice().reverse();
      const btn = 'padding:4px 10px;border:1px solid #a2a9b1;border-radius:3px;background:#f8f9fa;cursor:pointer;font:12px sans-serif';
      ov.innerHTML = `<div style="display:flex;gap:8px;align-items:center;padding:8px 12px;background:#eaecf0;font-weight:bold">
          <span style="flex:1">Activity log · ${list.length} entr${list.length === 1 ? 'y' : 'ies'} (kept in this browser)</span>
          <button data-copy style="${btn}">Copy as TSV</button><button data-clear style="${btn}">${clearArmed ? 'Click again to clear' : 'Clear'}</button>
          <button data-close style="${btn}">×</button></div>
        <div style="overflow:auto;padding:4px 12px">${list.length ? `<table style="border-collapse:collapse;width:100%">
          <tr style="text-align:left;color:#54595d"><th>When</th><th>Observation</th><th>File</th><th>Wikipedia</th><th>Wikidata</th><th>Thanked</th><th></th></tr>
          ${list.map(e => `<tr style="border-top:1px solid #eaecf0;vertical-align:top${e.undone ? ';opacity:.55' : ''}">
            <td style="white-space:nowrap;padding:4px 6px 4px 0">${esc(new Date(e.t).toLocaleString())}</td>
            <td style="padding:4px 6px">${e.obsId ? a('https://www.inaturalist.org/observations/' + e.obsId, e.taxon || e.obsId) : esc(e.taxon || '')}</td>
            <td style="padding:4px 6px;word-break:break-word">${e.file ? e.file.split(', ').map(f => a(commonsUrl(f), f)).join(', ') : '—'}${e.uploaded ? ' (new)' : ''}${e.conversion ? ` · ${esc(e.conversion)} conversion` : ''}${e.gifFile ? ' · GIF: ' + a(commonsUrl(e.gifFile), e.gifFile) : ''}</td>
            <td style="padding:4px 6px">${e.article ? a(enUrl(e.article), e.article) : '—'}${e.action ? ' · ' + esc(e.action) : ''}${e.revid ? ' · ' + a('https://en.wikipedia.org/w/index.php?diff=' + e.revid, 'diff') : ''}</td>
            <td style="padding:4px 6px">${e.wdQ ? a('https://www.wikidata.org/wiki/' + e.wdQ, e.wdQ) + (e.wdClaim ? ' (added)' : '') : '—'}</td>
            <td style="padding:4px 6px">${e.thanked ? '✓' : ''}</td>
            <td style="padding:4px 0">${e.undone ? 'undone' : (e.revid || e.wdClaim || e.talkRevid) ? `<button data-undo="${esc(e.id)}" style="${btn}">Undo</button>` : ''}</td></tr>`).join('')}
        </table>` : '<p style="color:#54595d">Nothing yet.</p>'}</div>`;
      ov.querySelector('[data-close]').onclick = () => ov.remove();
      ov.querySelector('[data-copy]').onclick = async ev => {
        const rows = [['time', 'observation', 'taxon', 'file', 'new upload', 'article', 'action', 'diff', 'wikidata', 'thanked', 'undone'],
          ...list.map(e => [e.t, 'https://www.inaturalist.org/observations/' + e.obsId, e.taxon, e.file, e.uploaded ? 'yes' : 'no', e.article || '', e.action || '',
            e.revid ? 'https://en.wikipedia.org/w/index.php?diff=' + e.revid : '', e.wdQ || '', e.thanked ? 'yes' : '', e.undone ? 'yes' : ''])];
        const tsv = rows.map(r => r.map(v => String(v ?? '').replace(/[\t\n]/g, ' ')).join('\t')).join('\n');
        try { await navigator.clipboard.writeText(tsv); ev.target.textContent = 'Copied'; }
        catch (e) { const ta = document.createElement('textarea'); ta.value = tsv; ov.append(ta); ta.select(); document.execCommand('copy'); ta.remove(); ev.target.textContent = 'Copied'; }
      };
      ov.querySelector('[data-clear]').onclick = () => { if (clearArmed) { activity.save([]); clearArmed = false; } else clearArmed = true; draw(); };
      ov.querySelectorAll('[data-undo]').forEach(b => {
        b.onclick = async () => {
          b.disabled = true; b.textContent = 'Undoing…';
          try { b.replaceWith(Object.assign(document.createElement('span'), { textContent: await undoEntry(b.dataset.undo) })); setTimeout(draw, 1500); }
          catch (e) { b.disabled = false; b.textContent = 'Undo'; alertInLog(e); }
        };
      });
    };
    const alertInLog = e => {
      const d = document.createElement('div');
      d.style.cssText = 'padding:6px 12px;background:#fee7e6;color:#d33';
      d.textContent = 'Undo failed: ' + (e.message || e);
      ov.insertBefore(d, ov.children[1]);
    };
    draw();
    document.body.append(ov);
    const onKey = e => { if (e.key === 'Escape') { ov.remove(); document.removeEventListener('keydown', onKey); } };
    document.addEventListener('keydown', onKey);
  }
  // Returns { html, qid?, claim? } (claim = id of the statement added, for undo).
  async function addToWikidata(taxonId, file, obsId, knownQid, prop = 'P18') {
    let q = knownQid;
    if (!q) {
      const r = await wd.get({ action: 'query', list: 'search', srsearch: `haswbstatement:P3151=${taxonId}`, srnamespace: 0, srlimit: 2 });
      const hits = r.query.search;
      if (!hits.length) return { html: `Wikidata: no item has iNaturalist taxon ID ${taxonId}; skipped.` };
      if (hits.length > 1) return { html: `Wikidata: several items have iNaturalist taxon ID ${taxonId}; skipped.` };
      q = hits[0].title;
    }
    const qLink = `<a href="https://www.wikidata.org/wiki/${esc(q)}" target="_blank">${esc(q)}</a>`;
    if (knownQid) {
      const ids = ((await wd.get({ action: 'wbgetclaims', entity: q, property: 'P3151' })).claims?.P3151 || []).map(c => String(c.mainsnak?.datavalue?.value));
      if (!ids.includes(String(taxonId))) return { html: `Wikidata ${qLink} ${ids.length ? `has iNaturalist taxon ID ${esc(ids.join(', '))}, not ${esc(taxonId)}` : 'has no iNaturalist taxon ID'}; image not added.`, qid: q };
    }
    return withLock('wd:' + q, async () => {
      const c = await wd.get({ action: 'wbgetclaims', entity: q, property: prop });
      const noun = prop === 'P10' ? 'a video' : 'an image';
      if (c.claims?.[prop]?.length) return { html: `Wikidata ${qLink} already has ${noun}; left as is.`, qid: q };
      const token = await wd.token();
      const res = await wd.post({
        action: 'wbcreateclaim', entity: q, property: prop, snaktype: 'value', value: JSON.stringify(file),
        token, assert: 'user', summary: obsId ? `Image from iNaturalist observation ${obsId}` : `Image chosen for the English Wikipedia article's infobox`, _case: prop === 'P10' ? 'WD-P10' : 'WD-P18',
      });
      return { html: `Added ${prop === 'P10' ? 'video' : 'image'} to Wikidata ${qLink}.`, qid: q, claim: res.claim?.id };
    });
  }

  // After you approve a photo for a taxon found by name (Wikidata had no iNaturalist ID), record the ID on the item —
  // only when the item has no P3151 at all and its taxon name (P225) is exactly iNaturalist's name for the taxon.
  async function addInatIdToWikidata(qid, taxon) {
    const qLink = `<a href="https://www.wikidata.org/wiki/${esc(qid)}" target="_blank">${esc(qid)}</a>`;
    return withLock('wd:' + qid, async () => {
      const c = await wd.get({ action: 'wbgetclaims', entity: qid });
      const has = (c.claims?.P3151 || []).map(x => String(x.mainsnak?.datavalue?.value));
      if (has.length) return { html: has.includes(String(taxon.id)) ? '' : `Wikidata ${qLink} already has iNaturalist taxon ID ${esc(has.join(', '))}; not changed.` };
      const names = (c.claims?.P225 || []).map(x => x.mainsnak?.datavalue?.value).filter(Boolean);
      if (!names.some(n => n.toLowerCase() === String(taxon.name).toLowerCase()))
        return { html: `Wikidata ${qLink}: taxon name ${names.length ? esc(names.join(', ')) : '(none)'} isn’t iNaturalist’s “${esc(taxon.name)}”; iNaturalist taxon ID not added.` };
      const token = await wd.token();
      const res = await wd.post({ action: 'wbcreateclaim', entity: qid, property: 'P3151', snaktype: 'value', value: JSON.stringify(String(taxon.id)),
        token, assert: 'user', summary: `iNaturalist taxon ID: ${taxon.name}, matched by name and confirmed by reviewing its iNaturalist photos`, _case: 'WD-P3151' });
      p3151Cache?.delete?.(qid);
      return { html: `Added iNaturalist taxon ID ${esc(taxon.id)} to Wikidata ${qLink}.`, claim: res.claim?.id };
    });
  }

  // Does the article's Wikidata item carry the observation's iNaturalist taxon ID (P3151)?
  const p3151Cache = new Map();
  async function verifyTaxon(art, expectedIds) {
    if (art.missing) return { status: 'none' };
    if (!art.qid) return { status: 'unknown', why: 'the article has no Wikidata item' };
    if (!p3151Cache.has(art.qid)) {
      p3151Cache.set(art.qid, wd.get({ action: 'wbgetclaims', entity: art.qid, property: 'P3151' })
        .then(c => (c.claims?.P3151 || []).map(x => String(x.mainsnak?.datavalue?.value)).filter(Boolean))
        .catch(e => { p3151Cache.delete(art.qid); throw e; }));
      capMap(p3151Cache, CACHE_CAP.p3151);
    }
    let ids;
    try { ids = await p3151Cache.get(art.qid); } catch (e) { return { status: 'unknown', why: 'Wikidata could not be reached', qid: art.qid }; }
    if (!ids.length) return { status: 'unknown', why: `${art.qid} has no iNaturalist taxon ID`, qid: art.qid };
    const ok = ids.some(id => expectedIds.map(String).includes(id));
    return { status: ok ? 'match' : 'mismatch', qid: art.qid, ids };
  }

  async function loadPanel(obsId, body) {
    if (!obsCache.has(obsId)) {
      obsCache.set(obsId, request('GET', `https://api.inaturalist.org/v1/observations/${obsId}`).then(r => trimObs(r.results[0])));
      capMap(obsCache, CACHE_CAP.obs);
    }
    let obs;
    try { obs = await obsCache.get(obsId); } catch (e) { obsCache.delete(obsId); throw e; }
    if (!obs?.taxon) { body.textContent = 'Observation has no taxon.'; return; }
    const photos = obs.observation_photos?.length
      ? [...obs.observation_photos].sort((a, b) => a.position - b.position).map(op => op.photo)
      : (obs.photos || []);
    // Genus or higher (iNat rank_level: species 10, genus 20): flag the whole panel in red.
    const highRank = (obs.taxon.rank_level ?? 0) >= 20;
    if (highRank) {
      const box = body.parentElement;
      box.style.border = '3px solid #d33';
      box.style.boxShadow = '0 0 0 2px rgba(221,51,51,.35), 0 2px 10px rgba(0,0,0,.3)';
    }
    const [item, place] = await Promise.all([taxonItem(obs.taxon.id), placeText(obs)]);
    // Article: the English Wikipedia sitelink of the item with this iNat taxon ID; otherwise the taxon name.
    let art = await cachedArticle(item?.enTitle || obs.taxon.name);
    if (art.missing && item?.enTitle) art = await cachedArticle(obs.taxon.name);
    const viaWikidata = !!item?.enTitle && !art.missing && art.title === item.enTitle;
    // Subspecies/variety/form without its own article: use the species article.
    const isInfra = obs.taxon.rank in INFRA;
    const speciesName = obs.taxon.name.split(' ').slice(0, 2).join(' ');
    if (isInfra && art.missing) {
      const pItem = obs.taxon.parent_id ? await taxonItem(obs.taxon.parent_id) : null;
      art = await cachedArticle(pItem?.enTitle || speciesName);
      if (art.missing && pItem?.enTitle) art = await cachedArticle(speciesName);
    }
    let hybridNote = '';
    if (!art.missing && isHybridTaxon(obs.taxon) !== articleIsHybrid(art)) {
      hybridNote = isHybridTaxon(obs.taxon)
        ? `${art.title} isn’t an article about this hybrid (it’s about a parent species or another taxon).`
        : `${art.title} is an article about a hybrid; this observation is ${obs.taxon.name}.`;
      art = { title: obs.taxon.name, missing: true };
    }
    const usingSpecies = isInfra && !art.missing && art.title !== obs.taxon.name && !(viaWikidata && art.qid === item?.qid);
    const redirected = !usingSpecies && !art.missing && art.title !== obs.taxon.name;
    // For the species-article fallback, the species' own iNat ID (the infraspecific taxon's parent) also counts.
    const expected = [obs.taxon.id, ...(usingSpecies && obs.taxon.parent_id ? [obs.taxon.parent_id] : [])];
    const verify = await verifyTaxon(art, expected);
    // A Wikidata taxon mismatch is shown as a warning only; it doesn't block edits.
    const taxonBlocked = () => false;
    const qLink = q => `<a href="https://www.wikidata.org/wiki/${esc(q)}" target="_blank">${esc(q)}</a>`;

    // Editable captions. photoCap: for the new photo. setCap: overall caption of a template set (pre-filled from the article).
    // Genus or higher: "Unidentified ''Aesculus'' in …" / "Unidentified Sapindaceae in …".
    // Without a place the caption would only repeat the article's own taxon, so it's left blank; kept when it still says
    // something the article title doesn't: "Unidentified …" (genus or higher), or a subspecies/variety on the species article.
    let photoCap = place || highRank || usingSpecies ? (highRank ? 'Unidentified ' : '') + taxonWiki(obs.taxon) + (place ? ` in ${place}` : '') : '';
    let setCap = null;
    let moreOpen = CONFIG.moreOptionsOpen;

    const render = (statusHtml = '') => {
      const info = art.missing ? null : getInfoboxImage(art.text);
      const kind = info?.kind || 'none';
      if (kind === 'set' && setCap === null) setCap = getInfoboxCaption(art.text);
      if (!arr && !art.missing && info) arr = freshArrangement();
      const editing = CONFIG.arrangementEditor && !!arr && !art.missing && !!info && !taxonBlocked();
      let current;
      const kTag = killers.of(obs.user);
      if (art.missing) current = `<div style="color:#d33">${hybridNote ? esc(hybridNote) : `No enwiki article named “${esc(obs.taxon.name)}”${isInfra ? ` or “${esc(speciesName)}”` : ''}.`} Photos can still be uploaded to Commons.</div>`;
      else if (!info) current = `<div style="color:#d33">No taxobox (Speciesbox, Taxobox, Automatic taxobox …) in this article.</div>`;
      else if (kind === 'none' && !info.image2) current = `<div>Infobox has no image ({{${esc(info.template)}}}).</div>`;
      else if (kind === 'none') current = `<div style="font-size:12px;margin-bottom:4px">No main image. This photo is in <b>image2</b> (the second slot); <b>Upload &amp; set</b> adds a main image above it${CONFIG.dragToSet ? ', or drag a photo onto it to replace it' : ''}.</div>`;
      else if (kind === 'file') current = `<div data-pv style="text-align:center"><a href="${esc(commonsUrl(info.image))}" target="_blank"><img data-single src="${esc(thumb(info.image, 360))}" style="max-width:100%;max-height:220px"></a></div>
        <div style="font-size:11px;color:#54595d;word-break:break-all;margin-top:2px">${esc(info.image)} <span data-dims></span></div>`;
      else current = `<div data-pv style="text-align:center;font-size:11px;color:#54595d">${CONFIG.renderTemplates ? 'Rendering…' : esc(info.raw)}</div>
        ${kind === 'set' && CONFIG.dragToSet ? `<div style="font-size:11px;color:#54595d;margin-top:4px">Drag a photo onto an image to replace it${appendTarget(info.raw) ? ', or onto the box below to add it' : ''}.</div>
        ${appendTarget(info.raw) ? '<div data-add style="margin-top:4px;padding:8px;border:2px dashed #a2a9b1;border-radius:3px;text-align:center;color:#54595d">+ Add to set</div>' : ''}` : ''}`;

      if (editing) current = arrangementHtml(kind === 'none' && !!arr.img2);
      if (info?.image2 && !editing) current += `<div style="margin-top:6px;text-align:center">${kind === 'none' ? '' : '<div style="font-size:11px;color:#54595d;text-align:left">Second image (image2):</div>'}
        <a href="${esc(commonsUrl(info.image2))}" target="_blank"><img data-img2 src="${esc(thumb(info.image2, 300))}" style="max-width:100%;max-height:${kind === 'none' ? 220 : 120}px"></a>
        <div style="font-size:11px;color:#54595d;word-break:break-all">${esc(info.image2)} <span data-dims2></span></div></div>`;

      const canSet = !art.missing && !!info && !taxonBlocked();
      const isSet = kind === 'set';
      const inputCss = 'width:100%;box-sizing:border-box;padding:4px;border:1px solid #a2a9b1;border-radius:2px;font:12px monospace';
      const keepTop = body.querySelector('[data-top]')?.scrollTop || 0, keepPh = body.querySelector('[data-photos]')?.scrollTop || 0;
      body.innerHTML = `<div data-top style="flex:0 0 auto;max-height:55vh;overflow:auto">
        <div style="margin-bottom:6px"><b>${art.missing ? esc(obs.taxon.name) : `<a href="${esc(enUrl(art.title))}" target="_blank">${esc(art.title)}</a>`}</b>
          <span style="color:${highRank ? '#d33;font-weight:bold' : '#54595d'}">(${esc(obs.taxon.rank)})</span></div>
        ${usingSpecies ? `<div style="background:#eaf3ff;padding:4px 6px;margin-bottom:8px;border-radius:2px">No article for this ${esc(obs.taxon.rank)} — using the species article.</div>` : ''}
        ${redirected ? `<div style="background:#fef6e7;padding:4px 6px;margin-bottom:8px;border-radius:2px">${viaWikidata ? `Found through Wikidata: the article for “${esc(obs.taxon.name)}” is titled <b>${esc(art.title)}</b>.` : `“${esc(obs.taxon.name)}” redirects to <b>${esc(art.title)}</b>.`}</div>` : ''}
        ${verify.status === 'mismatch' ? `<div style="background:#fee7e6;color:#d33;padding:4px 6px;margin-bottom:8px;border-radius:2px"><b>Different taxon:</b> the article’s Wikidata item ${qLink(verify.qid)} has iNaturalist taxon ID ${esc(verify.ids.join(', '))}, but this observation is taxon ${esc(expected.join(' / '))}. Check that this is the right article before saving.</div>` : ''}
        ${verify.status === 'unknown' ? `<div style="background:#fef6e7;padding:4px 6px;margin-bottom:8px;border-radius:2px;font-size:12px">Couldn’t confirm the article is about this taxon: ${verify.why.replace(/Q\d+/, m => qLink(m))}.</div>` : ''}
        ${verify.status === 'match' ? `<div style="color:#14866d;font-size:12px;margin-bottom:6px">✓ Same iNaturalist taxon on Wikidata (${qLink(verify.qid)})</div>` : ''}
        ${highRank ? `<div style="background:#fee7e6;color:#d33;font-weight:bold;padding:4px 6px;margin-bottom:8px;border-radius:2px">Observation is only identified to ${esc(obs.taxon.rank)} level.</div>` : ''}
        ${kTag ? `<div style="background:#fee7e6;border-left:4px solid #d33;padding:4px 6px;margin-bottom:8px;font-size:12px">${killNote(kTag)}. Using a photo asks for confirmation.</div>` : ''}
        ${blocked.of(obs.user) ? `<div style="background:#eaecf0;border-left:4px solid #54595d;padding:4px 6px;margin-bottom:8px;font-size:12px"><b>${esc(decodeEntities(obs.user.name || obs.user.login))}</b> is on your blocked list (${esc(blocked.of(obs.user).reason || 'no reason given')}); uploads are off for this observation.</div>` : ''}
        <div style="margin-bottom:10px">${current}</div>
        <label style="display:block;font-size:11px;color:#54595d">${editing ? 'Caption for one-click buttons (and for photos you drag in)' : isSet ? 'Caption for the new photo' : 'Caption'}</label>
        <input data-cap value="${esc(photoCap)}" style="${inputCss}">
        <div data-capv style="font-size:11px;color:#54595d;margin:2px 0 6px">${wikiToHtml(photoCap)}</div>
        ${isSet && !editing ? `<label style="display:block;font-size:11px;color:#54595d">Caption of the whole set (image_caption)</label>
        <input data-setcap value="${esc(setCap ?? '')}" style="${inputCss};margin-bottom:6px">` : ''}
        <label style="display:flex;gap:6px;align-items:center;font-size:12px;margin:2px 0 6px;cursor:pointer">
          <input type="checkbox" data-wd ${wdPref.get() ? 'checked' : ''}> Also add to Wikidata (only if the taxon’s item has no image)</label>
        <label style="display:flex;gap:6px;align-items:center;font-size:12px;margin:2px 0 6px;cursor:pointer" title="Posts a comment from your iNaturalist account naming the article. Nothing about your iNaturalist account goes to Wikipedia.">
          <input type="checkbox" data-thank ${thankPref.get() ? 'checked' : ''}> Thank the observer on iNaturalist (comment from your iNat account)</label>
        <div data-s style="margin-bottom:8px">${statusHtml}</div>
        <div style="display:flex;justify-content:space-between;font-size:12px;margin-bottom:6px">
          ${CONFIG.moreOptions ? `<span data-more style="color:#36c;cursor:pointer">${moreOpen ? '▾' : '▸'} More options</span>` : '<span></span>'}
          <a href="#" data-log style="color:#36c">Activity log</a></div></div>
        <div data-photos style="flex:1 1 auto;min-height:0;overflow:auto;border-top:1px solid #eaecf0;padding:8px 0 10px">
        <div style="display:grid;grid-template-columns:1fr 1fr;gap:8px">${photos.map((p, i) => {
          const ok = p.license_code in LICENSES;
          const st = jobState.get(p.id);
          // GIF length is only known after a job has measured it (measuring happens in the background, on click).
          const gif = isGif(p) ? gifState.get(p.id) : undefined;
          const gifLong = !!gif && gif.ms > CONFIG.maxGifSeconds * 1000;
          const wikiOk = canSet;
          const warn = wikiOk && isSet;
          const label = !ok ? `License ${esc(p.license_code || 'all rights reserved')}`
            : st === 'running' ? 'Working…' : st === 'done' ? 'Done ✓' : st === 'error' ? 'Failed — retry'
            : !wikiOk ? 'Upload to Commons' : warn ? 'Replace whole set' : 'Upload &amp; set';
          const color = !ok ? '#c8ccd1' : warn ? '#e8740c' : '#36c';
          const small = (op, text, enabled) => `<button data-op="${op}" data-i="${i}" ${ok && enabled && st !== 'running' ? '' : 'disabled'}
            style="flex:1;padding:3px 2px;font-size:11px;border-radius:2px;cursor:pointer;border:1px solid #a2a9b1;background:#f8f9fa;color:#202122">${text}</button>`;
          return `<div style="border:1px solid #c8ccd1;border-radius:3px;padding:4px;text-align:center">
            <img data-drag="${i}" draggable="${ok}" title="${ok && CONFIG.dragToSet ? 'Drag into the infobox preview' : ''}" src="${esc(/\.gif(\?|$)/i.test(p.url) ? p.url : p.url.replace('/square.', '/medium.'))}" style="width:100%;height:120px;object-fit:cover;cursor:${ok ? 'grab' : 'default'}">
            <div style="font-size:11px;color:#54595d">#${i + 1} · ${esc(p.license_code || 'ARR')}${photoDims(p) ? ` · ${photoDims(p)}` : ''}${isGif(p) ? ` · <b>GIF${gif ? ` ${(gif.ms / 1000).toFixed(1)} s` : ''}</b>` : ''} · <a href="https://www.inaturalist.org/photos/${p.id}" target="_blank">photo</a></div>
            ${gifLong ? `<div style="font-size:11px;color:#36c">Longer than ${CONFIG.maxGifSeconds} s: goes in as WebM video (MOS:ANIMATION)</div>` : ''}
            <button data-op="quick" data-i="${i}" ${ok && st !== 'running' ? '' : 'disabled'} style="width:100%;margin-top:3px;padding:4px;border-radius:2px;cursor:pointer;
              border:1px solid ${color};background:${ok ? color : '#eaecf0'};color:${ok ? '#fff' : '#72777d'};font-weight:bold">${label}</button>
            ${CONFIG.moreOptions && moreOpen ? `<div style="display:flex;gap:4px;margin-top:4px">${small('below', 'Below infobox', wikiOk)}${small('upload', 'Commons only', true)}</div>` : ''}
          </div>`;
        }).join('')}</div></div>`;
      body.querySelector('[data-top]').scrollTop = keepTop;
      body.querySelector('[data-photos]').scrollTop = keepPh;

      const capIn = body.querySelector('[data-cap]'), capV = body.querySelector('[data-capv]');
      capIn.oninput = () => { photoCap = capIn.value; capV.innerHTML = wikiToHtml(photoCap); };
      const wdBox = body.querySelector('[data-wd]');
      wdBox.onchange = () => wdPref.set(wdBox.checked);
      const thBox = body.querySelector('[data-thank]');
      thBox.onchange = () => thankPref.set(thBox.checked);
      const logLink = body.querySelector('[data-log]');
      if (logLink) logLink.onclick = e => { e.preventDefault(); openLog(); };
      const setIn = body.querySelector('[data-setcap]');
      if (setIn) setIn.oninput = () => { setCap = setIn.value; };
      const more = body.querySelector('[data-more]');
      if (more) more.onclick = () => { moreOpen = !moreOpen; render(body.querySelector('[data-s]')?.innerHTML || ''); };
      body.querySelectorAll('button[data-op]').forEach(b => { b.onclick = () => go(+b.dataset.i, { kind: b.dataset.op }); });
      body.querySelectorAll('img[data-drag]').forEach(img => {
        img.ondragstart = e => { e.dataTransfer.setData('text/x-inat-photo', img.dataset.drag); e.dataTransfer.effectAllowed = 'copy'; };
      });
      if (CONFIG.dragToSet) wireDrops(kind, info);
      const dims2 = body.querySelector('[data-dims2]');
      if (dims2) imageSizes([info.image2]).then(([sz]) => {
        if (!sz || !dims2.isConnected) return;
        dims2.innerHTML = `· ${sz.width}×${sz.height}px` + (sz.width < CONFIG.minImageWidth ? ` <b style="color:#e8740c">narrower than ${CONFIG.minImageWidth}px</b>` : '');
      });
      const dims = body.querySelector('[data-dims]');
      if (dims) imageSizes([info.image]).then(([sz]) => {
        if (!sz || !dims.isConnected) return;
        const small = sz.width < CONFIG.minImageWidth;
        dims.innerHTML = `· ${sz.width}×${sz.height}px` + (small ? ` <b style="color:#e8740c">narrower than ${CONFIG.minImageWidth}px</b>` : '');
      });
      if (editing) wireArrangement();
      if (CONFIG.renderTemplates && !editing && (kind === 'set' || kind === 'crop')) mountPreview(info, kind);
    };

    // Index of the observation photo being dragged (from the panel, or a photo URL dragged from the iNat page).
    const draggedIndex = e => {
      const d = e.dataTransfer.getData('text/x-inat-photo');
      if (d !== '') return +d;
      const url = e.dataTransfer.getData('text/uri-list') || e.dataTransfer.getData('text/plain');
      const id = (url.match(/\/photos\/(\d+)/) || [])[1];
      const i = photos.findIndex(p => String(p.id) === id);
      return i >= 0 ? i : null;
    };
    const dropTarget = (el, onDrop) => {
      el.addEventListener('dragover', e => { e.preventDefault(); e.dataTransfer.dropEffect = 'copy'; el.classList.add('inat-drop'); el.style.outline = '3px solid #36c'; });
      el.addEventListener('dragleave', () => { el.classList.remove('inat-drop'); el.style.outline = ''; });
      el.addEventListener('drop', e => {
        e.preventDefault(); e.stopPropagation();
        el.classList.remove('inat-drop'); el.style.outline = '';
        const i = draggedIndex(e);
        if (i === null || !(photos[i].license_code in LICENSES)) return status('<span style="color:#d33">That photo can’t be used (license or not from this observation).</span>');
        onDrop(i);
      });
    };
    const wireDrops = (kind) => {
      const single = body.querySelector('img[data-single]');
      if (single) dropTarget(single, i => go(i, { kind: 'quick' }));
      const add = body.querySelector('[data-add]');
      if (add) dropTarget(add, i => go(i, { kind: 'append' }));
      const img2 = body.querySelector('img[data-img2]');
      if (img2) dropTarget(img2, i => go(i, { kind: 'image2' }));
    };

    const mountPreview = async (info, kind) => {
      const pv = body.querySelector('[data-pv]');
      try {
        const html = await renderWikitext(art.title, info.raw);
        if (!pv.isConnected) return;
        const root = mountHtml(pv, html);
        if (!CONFIG.dragToSet) return;
        root.querySelectorAll('img').forEach(img => {
          const file = fileOfImg(img);
          if (!file) return;
          if (kind === 'crop') dropTarget(img, i => go(i, { kind: 'quick' }));
          else dropTarget(img, i => go(i, { kind: 'slot', target: file }));
        });
      } catch (e) {
        pv.textContent = 'Preview failed: ' + (e.message || e);
      }
    };

    const status = html => { const s = body.querySelector('[data-s]'); if (s) s.innerHTML = html; };
    // Measure GIFs once; re-render when each result arrives.
    const gifState = new Map();   // photo id → { ms, frames } once a job has measured it

    if (!openPanels.has(obsId)) openPanels.set(obsId, new Set());
    const refresh = async html => {
      if (!body.isConnected) { dropPanel(obsId, refresh); return; }
      if (!art.missing) art = await cachedArticle(art.title);
      render(html);
    };
    refresh.body = body;   // lets sweepPanels() see when this panel has gone from the page
    openPanels.get(obsId).add(refresh);
    sweepPanels();

    // Wikitext change for each action. Returns { text, label } (text unchanged → nothing to do).
    const transform = (op, text, file) => {
      switch (op.kind) {
        case 'quick': {
          const r = setInfoboxImage(text, file, CONFIG.blankCaptionOnReplace, op.caption);
          return { text: r.text, label: { replace: 'Replaced infobox image', add: 'Added infobox image', caption: 'Updated caption', same: '' }[r.action], summary: 'infobox' };
        }
        case 'slot': {
          let t = editInfoboxImageValue(text, v => replaceInSet(v, op.target, file, op.caption));
          if (op.setCaption !== null) t = setInfoboxCaption(t, op.setCaption);
          return { text: t, label: `Replaced ${esc(op.target)} in the set`, summary: 'set' };
        }
        case 'append': {
          let t = editInfoboxImageValue(text, v => appendToSet(v, file, op.caption));
          if (op.setCaption !== null) t = setInfoboxCaption(t, op.setCaption);
          return { text: t, label: 'Added to the set', summary: 'set' };
        }
        case 'below':
          return { text: addBelowInfobox(text, file, op.caption), label: 'Added below the infobox', summary: 'below' };
        case 'image2':
          return { text: setInfoboxImage2(text, file, op.caption), label: 'Replaced the second infobox image (image2)', summary: 'infobox' };
      }
    };

    const talkStep = async (entry, st) => {
      st('Checking the talk page for a photo request…');
      try {
        const t = await clearTalkPhotoFlags(entry.article, entry.revid);
        if (!t) return '';
        entry.talkRevid = t.revid;
        return `<br>Removed ${esc(t.removed.join(', '))} from the <a href="https://en.wikipedia.org/w/index.php?diff=${t.revid}" target="_blank">talk page</a>.`;
      } catch (e) { log(e); return `<br><span style="color:#d33">Talk page not updated: ${esc(e.message || e)}</span>`; }
    };

    // ---------- arrangement editor ----------
    // arr: { items: [{ file?, raw?, caption, orig, replaced?, isNew?, photoIndex? }], group, dirty }
    let arr = null, arrBusy = false;
    const freshArrangement = () => {
      const a = readArrangement(art.text);
      if (a && a.mode === 'slots') return { mode: 'slots', slots: { image: a.slots.image && { ...a.slots.image }, image2: a.slots.image2 && { ...a.slots.image2 } }, items: [], dirty: false };
      return a && a.items ? { items: a.items.map(x => ({ ...x })), group: a.group, img2: a.img2 ? { ...a.img2 } : null, dirty: false } : null;
    };
    const tileImg = it => it.isNew
      ? (isGif(photos[it.photoIndex]) ? photos[it.photoIndex].url : photos[it.photoIndex].url.replace('/square.', '/medium.'))
      : thumb(it.file, 240);
    const SLOT_LABEL = { image: 'Main image', image2: 'Second image (image2)' };
    const slotsHtml = () => {
      const inputCss = 'width:100%;box-sizing:border-box;padding:3px;border:1px solid #a2a9b1;border-radius:2px;font:11px monospace';
      const sm = 'padding:0 6px;border:1px solid #a2a9b1;border-radius:2px;background:#fff;cursor:pointer;font:11px sans-serif';
      const S = arr.slots, both = S.image && S.image2;
      const uploads = ['image', 'image2'].filter(k => S[k]?.isNew).length;
      const tile = k => {
        const it = S[k];
        if (!it) return `<div data-slot="${k}" style="padding:14px 8px;border:2px dashed #a2a9b1;border-radius:3px;text-align:center;color:#54595d;font-size:12px">${SLOT_LABEL[k]} (empty): drop a photo here</div>`;
        return `<div data-slot="${k}" style="background:#fff;border:2px solid ${it.isNew ? '#36c' : '#c8ccd1'};border-radius:3px;padding:3px">
          <div style="font-size:10px;color:#54595d;margin-bottom:2px">${SLOT_LABEL[k]}</div>
          <div style="position:relative;text-align:center">
            <img src="${esc(tileImg(it))}" style="max-width:100%;max-height:170px;display:block;margin:auto">
            ${it.isNew ? `<span style="position:absolute;top:2px;left:2px;background:#36c;color:#fff;font:bold 10px sans-serif;padding:1px 4px;border-radius:2px">new · photo #${it.photoIndex + 1}</span>` : ''}
          </div>
          ${it.isNew ? '' : `<div style="font-size:10px;color:#54595d;word-break:break-all">${esc(it.file)} <span data-tdims="${esc(it.file)}"></span></div>`}
          <input data-sc="${k}" value="${esc(it.caption || '')}" placeholder="Caption (${k === 'image' ? 'image_caption' : 'image2_caption'})" style="${inputCss};margin-top:2px">
          <div style="display:flex;gap:3px;justify-content:flex-end;margin-top:2px">
            <button data-swap title="Swap the two images" style="${sm}">⇅</button>
            <button data-srm="${k}" title="Remove this image" style="${sm}">×</button>
          </div></div>`;
      };
      return `<div data-arr style="border:1px solid #c8ccd1;border-radius:3px;padding:6px;background:#f8f9fa">
        <div style="font-size:11px;color:#54595d;margin-bottom:5px">The infobox has two image slots, each with its own caption. Drag a photo onto a slot to fill or replace it; edit captions, then save.</div>
        <div style="display:flex;flex-direction:column;gap:6px">${tile('image')}${tile('image2')}</div>
        ${both ? '' : ''}
        <button data-save ${arr.dirty && !arrBusy ? '' : 'disabled'} style="width:100%;margin-top:6px;padding:9px;border-radius:3px;border:1px solid #14866d;background:${arr.dirty && !arrBusy ? '#14866d' : '#c8ccd1'};color:#fff;font:bold 14px sans-serif;cursor:pointer">
          ${arrBusy ? 'Saving…' : `Save images${uploads ? ` (uploads ${uploads} photo${uploads === 1 ? '' : 's'})` : ''}`}</button>
        ${arr.dirty && !arrBusy ? '<div style="text-align:right;margin-top:3px"><a href="#" data-reset style="font-size:11px;color:#36c">Discard changes</a></div>' : ''}
      </div>`;
    };
    const wireSlots = () => {
      const rerender = () => render(body.querySelector('[data-s]')?.innerHTML || '');
      body.querySelectorAll('[data-sc]').forEach(inp => { inp.oninput = () => { arr.slots[inp.dataset.sc].caption = inp.value; markDirty(); }; });
      body.querySelectorAll('[data-swap]').forEach(b => { b.onclick = () => { [arr.slots.image, arr.slots.image2] = [arr.slots.image2, arr.slots.image]; arr.dirty = true; rerender(); }; });
      body.querySelectorAll('[data-srm]').forEach(b => { b.onclick = () => { arr.slots[b.dataset.srm] = null; arr.dirty = true; rerender(); }; });
      if (!CONFIG.dragToSet) return;
      body.querySelectorAll('[data-slot]').forEach(el => dropTarget(el, i => {
        const k = el.dataset.slot;
        // Separate slots each carry their own caption, so a dropped photo always gets the default caption.
        arr.slots[k] = { isNew: true, photoIndex: i, caption: photoCap.trim(), file: null, orig: null, replaced: true };
        arr.dirty = true; rerender();
      }));
    };
    const arrangementHtml = image2Only => {
      if (arr.mode === 'slots') return slotsHtml();
      const n = arr.items.length, newCount = arr.items.filter(x => x.isNew).length;
      const inputCss = 'width:100%;box-sizing:border-box;padding:3px;border:1px solid #a2a9b1;border-radius:2px;font:11px monospace';
      const sm = 'padding:0 5px;border:1px solid #a2a9b1;border-radius:2px;background:#fff;cursor:pointer;font:11px sans-serif';
      return `<div data-arr style="border:1px solid #c8ccd1;border-radius:3px;padding:6px;background:#f8f9fa">
        <div style="font-size:11px;color:#54595d;margin-bottom:5px">${image2Only ? 'Main image slot (empty). ' : ''}Drag photos onto an image to replace it, or onto <b>+ Add</b>. Edit captions, then save.</div>
        ${n ? `<div style="display:grid;grid-template-columns:repeat(${n === 1 ? 1 : 2},minmax(0,1fr));gap:6px">${arr.items.map((it, k) => `
          <div data-tile="${k}" style="background:#fff;border:2px solid ${it.isNew ? '#36c' : '#c8ccd1'};border-radius:3px;padding:3px">
            <div style="position:relative;text-align:center">
              <img src="${esc(tileImg(it))}" style="max-width:100%;max-height:${n === 1 ? 200 : 110}px;display:block;margin:auto">
              ${it.isNew ? `<span style="position:absolute;top:2px;left:2px;background:#36c;color:#fff;font:bold 10px sans-serif;padding:1px 4px;border-radius:2px">new · photo #${it.photoIndex + 1}</span>` : ''}
            </div>
            ${it.isNew ? '' : `<div style="font-size:10px;color:#54595d;word-break:break-all">${esc(it.file)} <span data-tdims="${esc(it.file)}"></span></div>`}
            <input data-ic="${k}" value="${esc(it.caption || '')}" placeholder="${n === 1 ? 'Caption' : 'Caption ' + (k + 1)}" style="${inputCss};margin-top:2px">
            <div style="display:flex;gap:3px;justify-content:flex-end;margin-top:2px">
              ${n > 1 ? `<button data-mv="${k}" data-d="-1" ${k === 0 ? 'disabled' : ''} title="Move earlier" style="${sm}">◀</button><button data-mv="${k}" data-d="1" ${k === n - 1 ? 'disabled' : ''} title="Move later" style="${sm}">▶</button>` : ''}
              <button data-rm="${k}" title="Remove from the infobox" style="${sm}">×</button>
            </div>
          </div>`).join('')}</div>` : '<div style="font-size:12px;margin-bottom:4px">No image yet.</div>'}
        ${n > 1 ? `<label style="display:block;font-size:11px;color:#54595d;margin-top:5px">Group caption (image_caption) — not added unless you type one</label>
          <input data-gc value="${esc(arr.group || '')}" style="${inputCss}">` : ''}
        <div data-arr-add style="margin-top:6px;padding:8px;border:2px dashed #a2a9b1;border-radius:3px;text-align:center;color:#54595d;font-size:12px">+ Add: drop a photo here${n === 1 ? ' (makes a multiple-image arrangement)' : ''}</div>
        ${arr.img2 ? (arr.img2.removed
          ? '<div style="margin-top:6px;font-size:11px;color:#54595d">Second image (image2) will be removed.</div>'
          : `<div style="font-size:11px;color:#54595d;margin-top:8px">Second image (image2)</div>
          <div data-tile2 style="background:#fff;border:2px solid ${arr.img2.isNew ? '#36c' : '#c8ccd1'};border-radius:3px;padding:3px">
            <div style="position:relative;text-align:center">
              <img src="${esc(tileImg(arr.img2))}" style="max-width:100%;max-height:150px;display:block;margin:auto">
              ${arr.img2.isNew ? `<span style="position:absolute;top:2px;left:2px;background:#36c;color:#fff;font:bold 10px sans-serif;padding:1px 4px;border-radius:2px">new · photo #${arr.img2.photoIndex + 1}</span>` : ''}
            </div>
            ${arr.img2.isNew ? '' : `<div style="font-size:10px;color:#54595d;word-break:break-all">${esc(arr.img2.file)} <span data-tdims="${esc(arr.img2.file)}"></span></div>`}
            <input data-i2c value="${esc(arr.img2.caption || '')}" placeholder="Caption (image2_caption)" style="${inputCss};margin-top:2px">
            <div style="display:flex;justify-content:flex-end;margin-top:2px"><button data-i2rm title="Remove the second image" style="${sm}">×</button></div>
          </div>`) : ''}
        <button data-save ${arr.dirty && !arrBusy && (n || arr.img2) ? '' : 'disabled'} style="width:100%;margin-top:6px;padding:9px;border-radius:3px;border:1px solid #14866d;background:${arr.dirty && !arrBusy && (n || arr.img2) ? '#14866d' : '#c8ccd1'};color:#fff;font:bold 14px sans-serif;cursor:pointer">
          ${arrBusy ? 'Saving…' : `Save arrangement${newCount + (arr.img2?.isNew && !arr.img2.removed ? 1 : 0) ? ` (uploads ${newCount + (arr.img2?.isNew && !arr.img2.removed ? 1 : 0)} photo${newCount + (arr.img2?.isNew && !arr.img2.removed ? 1 : 0) === 1 ? '' : 's'})` : ''}`}</button>
        ${arr.dirty && !arrBusy ? '<div style="text-align:right;margin-top:3px"><a href="#" data-reset style="font-size:11px;color:#36c">Discard changes</a></div>' : ''}
      </div>`;
    };
    // Typing in a caption: update the buttons in place (no re-render, so the cursor stays in the field).
    const markDirty = () => {
      arr.dirty = true;
      const b = body.querySelector('[data-save]');
      if (b && !arrBusy && (arr.mode === 'slots' || arr.items.length || arr.img2)) { b.disabled = false; b.style.background = '#14866d'; }
      if (b && !body.querySelector('[data-reset]')) {
        const d = document.createElement('div');
        d.style.cssText = 'text-align:right;margin-top:3px';
        d.innerHTML = '<a href="#" data-reset style="font-size:11px;color:#36c">Discard changes</a>';
        d.firstChild.onclick = e => { e.preventDefault(); arr = freshArrangement(); render(); };
        b.after(d);
      }
    };
    // Default caption for a photo dragged in: alone → the usual caption; in an arrangement → only if every other image has a caption.
    const newItem = (i, orig = null, replacing = -1) => {
      const others = arr.items.filter((_, k) => k !== replacing);
      const caption = !others.length || others.every(x => (x.caption || '').trim()) ? photoCap.trim() : '';
      return { isNew: true, photoIndex: i, caption, orig, replaced: orig != null };
    };
    const wireArrangement = () => {
      const reset0 = body.querySelector('[data-reset]');
      if (reset0) reset0.onclick = e => { e.preventDefault(); arr = freshArrangement(); render(); };
      const save0 = body.querySelector('[data-save]');
      if (save0) save0.onclick = () => goArrangement();
      if (arr.mode === 'slots') {
        body.querySelectorAll('[data-tdims]').forEach(sp => imageSizes([sp.dataset.tdims]).then(([sz]) => {
          if (!sz || !sp.isConnected) return;
          sp.innerHTML = `· ${sz.width}×${sz.height}px` + (sz.width < CONFIG.minImageWidth ? ` <b style="color:#e8740c">narrower than ${CONFIG.minImageWidth}px</b>` : '');
        }));
        return wireSlots();
      }
      body.querySelectorAll('[data-tdims]').forEach(sp => imageSizes([sp.dataset.tdims]).then(([sz]) => {
        if (!sz || !sp.isConnected) return;
        sp.innerHTML = `· ${sz.width}×${sz.height}px` + (sz.width < CONFIG.minImageWidth ? ` <b style="color:#e8740c">narrower than ${CONFIG.minImageWidth}px</b>` : '');
      }));
      body.querySelectorAll('[data-ic]').forEach(inp => { inp.oninput = () => { arr.items[+inp.dataset.ic].caption = inp.value; markDirty(); }; });
      const gc = body.querySelector('[data-gc]');
      if (gc) gc.oninput = () => { arr.group = gc.value; markDirty(); };
      const i2c = body.querySelector('[data-i2c]');
      if (i2c) i2c.oninput = () => { arr.img2.caption = i2c.value; markDirty(); };
      const i2rm = body.querySelector('[data-i2rm]');
      if (i2rm) i2rm.onclick = () => { arr.img2.removed = true; arr.dirty = true; render(body.querySelector('[data-s]')?.innerHTML || ''); };
      body.querySelectorAll('[data-mv]').forEach(b => { b.onclick = () => {
        const k = +b.dataset.mv, j = k + +b.dataset.d;
        [arr.items[k], arr.items[j]] = [arr.items[j], arr.items[k]];
        arr.dirty = true; render(body.querySelector('[data-s]')?.innerHTML || '');
      }; });
      body.querySelectorAll('[data-rm]').forEach(b => { b.onclick = () => {
        arr.items.splice(+b.dataset.rm, 1); arr.dirty = true; render(body.querySelector('[data-s]')?.innerHTML || '');
      }; });
      const reset = body.querySelector('[data-reset]');
      if (reset) reset.onclick = e => { e.preventDefault(); arr = freshArrangement(); render(); };
      const save = body.querySelector('[data-save]');
      if (save) save.onclick = () => goArrangement();
      if (!CONFIG.dragToSet) return;
      body.querySelectorAll('[data-tile]').forEach(t => dropTarget(t, i => {
        const k = +t.dataset.tile, old = arr.items[k];
        arr.items[k] = newItem(i, old.orig, k);
        if (old.isNew) arr.items[k].replaced = old.replaced;
        arr.dirty = true; render(body.querySelector('[data-s]')?.innerHTML || '');
      }));
      const add = body.querySelector('[data-arr-add]');
      if (add) dropTarget(add, i => { arr.items.push(newItem(i)); arr.dirty = true; render(body.querySelector('[data-s]')?.innerHTML || ''); });
      const t2 = body.querySelector('[data-tile2]');
      if (t2) dropTarget(t2, i => {
        const old = arr.img2;
        const caption = arr.items.length && arr.items.every(x => (x.caption || '').trim()) ? photoCap.trim() : '';
        arr.img2 = { isNew: true, photoIndex: i, caption, raw: old.raw, file: null, replaced: true };
        arr.dirty = true; render(body.querySelector('[data-s]')?.innerHTML || '');
      });
    };

    // Upload one photo for an arrangement (GIF rules, structured data). Returns the upload result plus a note.
    const uploadOne = async (photo, caption, st) => {
      let convert = false, commonsOnly = false, note = '';
      if (isGif(photo)) {
        st('Checking GIF length…');
        const g = await gifInfo(photo);
        if (g) gifState.set(photo.id, g);
        const long = !g || g.ms > CONFIG.maxGifSeconds * 1000;
        if (long && g && canConvertGifs()) convert = true;
        else if (long) { commonsOnly = true; note = `<br><span style="color:#d33">Photo #${photos.indexOf(photo) + 1} is a GIF over ${CONFIG.maxGifSeconds} s that couldn’t be converted: uploaded to Commons but left out of the infobox (MOS:ANIMATION).</span>`; }
      }
      const desc = caption ? commonsDescription(caption) : undefined;
      const r = convert ? await uploadConvertedGif(obs, photo, st, desc, item?.commonsCat) : await uploadToCommons(obs, photo, st, desc, item?.commonsCat);
      if (r.uploaded && CONFIG.structuredData) {
        st('Adding structured data on Commons…');
        try {
          await addStructuredData(r.file, obs, photo, item, caption);
          if (r.gifUploaded) await addStructuredData(r.gifFile, obs, photo, item, caption);
        } catch (e) { log(e); note += `<br><span style="color:#d33">Structured data not added to ${esc(r.file)}: ${esc(e.message || e)}</span>`; }
      }
      if (r.method === 'lossy') note += `<br><span style="color:#ac6600">${esc(r.file)}: lossless encoder blocked (${esc(r.losslessError)}); high-quality lossy conversion, original GIF: ${esc(r.gifFile)}</span>`;
      return { ...r, commonsOnly, note };
    };

    // Save the staged arrangement in the background: upload new photos in order, then one Wikipedia edit.
    const goArrangement = async () => {
      if (!arr || !arr.dirty || arrBusy) return;
      if (taxonBlocked()) return status('<span style="color:#d33">Blocked: the article is about a different taxon (see above).</span>');
      const slotsMode = arr.mode === 'slots';
      const snap = slotsMode
        ? { items: [], slots: { image: arr.slots.image && { ...arr.slots.image }, image2: arr.slots.image2 && { ...arr.slots.image2 } } }
        : { items: arr.items.map(x => ({ ...x })), group: (arr.group || '').trim(), img2: arr.img2 ? { ...arr.img2 } : null };
      const wantWikidata = wdPref.get(), wantThanks = thankPref.get();
      const fresh = slotsMode ? ['image', 'image2'].map(k => snap.slots[k]).filter(x => x && x.isNew) : [...snap.items.filter(x => x.isNew), ...(snap.img2?.isNew && !snap.img2.removed ? [snap.img2] : [])];
      arrBusy = true;
      render('Saving…');
      const toast = jobToast(`${obs.taxon.name} · infobox images`, fresh[0] ? photos[fresh[0].photoIndex].url : thumb(snap.items[0]?.file || '', 80));
      const st = t => { toast.set(esc(t)); if (body.isConnected) status(esc(t)); };
      const entry = { obsId: obs.id, taxon: obs.taxon.name, kind: 'arrangement', uploaded: false };
      let msg = '', firstUpload = null;
      try {
        for (const [k, it] of fresh.entries()) {
          const ph = photos[it.photoIndex];
          const r = await uploadOne(ph, (it.caption || '').trim(), t => st(`Photo ${k + 1} of ${fresh.length}: ${t}`));
          msg += `${msg ? '<br>' : ''}${r.uploaded ? 'Uploaded' : r.upgraded ? 'Same picture already on Commons; higher-resolution version uploaded over it:' : r.sameAs ? 'Same picture already on Commons (as large or larger), used:' : 'Already on Commons:'} <a href="${esc(commonsUrl(r.file))}" target="_blank">${esc(r.file)}</a>${r.note}`;
          if (r.commonsOnly) { it.skip = true; continue; }
          it.file = r.file;
          if (r.uploaded) entry.uploaded = true;
          firstUpload ||= r;
        }
        if (slotsMode) {
          const slots = {};
          for (const k of ['image', 'image2']) {
            const it = snap.slots[k];
            slots[k] = !it ? null : it.skip ? undefined : { ...it, caption: (it.caption || '').trim() };   // skipped (unconvertible GIF): leave the slot as it is
          }
          const used = ['image', 'image2'].map(k => slots[k]).filter(Boolean);
          entry.file = used.map(x => x.file).join(', ');
          st('Waiting to edit Wikipedia…');
          msg += await withLock(art.title, async () => {
            st('Updating Wikipedia…');
            art = await cachedArticle(art.title, true);
            const before = getInfoboxImage(art.text);
            entry.firstImage = !before || (before.kind === 'none' && !before.image2);
            const newText = writeSlots(art.text, slots);
            entry.article = art.title;
            if (newText === art.text) return '<br>Article already up to date.';
            const summary = (used.length ? `Infobox image${used.length > 1 ? 's' : ''}: ${used.map(x => `[[:File:${x.file}]]`).join(', ')}` : 'Infobox images').slice(0, 400) + ` (iNaturalist observation ${obs.id})`;
            const edit = await saveArticle(art, newText, summary);
            entry.revid = edit.newrevid;
            entry.action = used.length > 1 ? 'infobox images (image + image2)' : 'infobox image';
            art = await cachedArticle(art.title, true);
            return `<br>Saved the infobox (${entry.action}) — <a href="https://en.wikipedia.org/w/index.php?diff=${edit.newrevid}" target="_blank">diff</a>`;
          });
        }
        const finalItems = slotsMode ? [] : snap.items.filter(x => !x.skip).map(x => ({ ...x, caption: (x.caption || '').trim() }));
        const img2 = slotsMode || !snap.img2 ? undefined : snap.img2.removed ? { remove: true } : snap.img2.skip ? undefined : { ...snap.img2, caption: (snap.img2.caption || '').trim() };
        if (!slotsMode && !finalItems.length && !img2) throw new Error('Nothing left to put in the infobox.');
        if (!slotsMode) entry.file = [...finalItems, ...(img2 && !img2.remove ? [img2] : [])].map(x => x.file).join(', ');
        if (!slotsMode) msg += await withLock(art.title, async () => {
          st('Updating Wikipedia…');
          art = await cachedArticle(art.title, true);
          const before = getInfoboxImage(art.text);
          entry.firstImage = !before || (before.kind === 'none' && !before.image2);
          const newText = writeArrangement(art.text, finalItems, snap.group, img2);
          entry.article = art.title;
          if (newText === art.text) return '<br>Article already up to date.';
          const files = [...finalItems, ...(img2 && !img2.remove ? [img2] : [])].map(x => `[[:File:${x.file}]]`).join(', ');
          const summary = (`Infobox image${finalItems.length > 1 ? 's' : ''}: ${files}`).slice(0, 400) + ` (iNaturalist observation ${obs.id})`;
          const edit = await saveArticle(art, newText, summary);
          entry.revid = edit.newrevid;
          entry.action = finalItems.length > 1 ? `arrangement of ${finalItems.length} images` : 'infobox image';
          art = await cachedArticle(art.title, true);
          return `<br>Saved the infobox (${entry.action}) — <a href="https://en.wikipedia.org/w/index.php?diff=${edit.newrevid}" target="_blank">diff</a>`;
        });
        if (entry.revid && entry.firstImage && CONFIG.clearTalkFlags) msg += await talkStep(entry, st);
        // Wikidata: the first photo added for the infobox (one file only, never a set).
        if (wantWikidata && firstUpload) {
          st('Checking Wikidata…');
          try {
            const w = await addToWikidata(obs.taxon.id, firstUpload.file, obs.id, item?.qid, firstUpload.video ? 'P10' : 'P18');
            msg += '<br>' + w.html; entry.wdQ = w.qid; entry.wdClaim = w.claim;
          } catch (e) { log(e); msg += `<br><span style="color:#d33">Wikidata: ${esc(e.message || e)}</span>`; }
        }
        if (entry.revid && fresh.length && wantThanks && !activity.all().some(e => String(e.obsId) === String(obs.id) && e.thanked)) {
          st('Thanking the observer on iNaturalist…');
          try { await thankObserver(obs.id, entry.article); entry.thanked = true; msg += '<br>Thanked the observer on iNaturalist.'; }
          catch (e) { log(e); msg += `<br><span style="color:#d33">Thank-you comment not posted: ${esc(e.message || e)}</span>`; }
        }
        const entryId = activity.add(entry);
        if (entry.revid) usedObservers.credit([obs.user]);
        if (entry.revid) { badgeRefresh([obs.id]); wmTaxonSet(obs.id, entry.article); }
        arrBusy = false; arr = null;
        toast.done(msg, true, entry.revid || entry.wdClaim ? [['Undo', async () => {
          const t = await undoEntry(entryId);
          if (!art.missing) art = await cachedArticle(art.title, true);
          arr = null;
          refreshPanels(obsId, esc(t));
          return document.createTextNode(t);
        }]] : []);
        refreshPanels(obsId, `<span style="color:#14866d">${msg}</span>`);
      } catch (e) {
        log(e);
        arrBusy = false;
        const m = `<span style="color:#d33">Error: ${esc(e.message || e)}</span>${msg ? '<br>' + msg : ''}`;
        toast.done(m, false);
        refreshPanels(obsId, m);
      }
    };

    // Runs in the background: the popup can close and other jobs can start meanwhile.
    const go = async (i, op) => {
      const photo = photos[i];
      if (jobState.get(photo.id) === 'running') return;
      if (blocked.of(obs.user)) return status(`<span style="color:#d33">${esc(obs.user.login || obs.user.name)} is on your blocked list; nothing uploaded.</span>`);
      if (!(await killerConfirm([obs.user]))) return;
      if (!(await dupeConfirm([{ taxonName: obs.taxon?.name, user: obs.user, obs, photo }]))) return;
      if (taxonBlocked() && op.kind !== 'upload' && !(op.kind === 'quick' && art.missing)) {
        if (op.kind !== 'quick') return status('<span style="color:#d33">Blocked: the article is about a different taxon (see above).</span>');
        op = { kind: 'upload' };   // single-click on a blocked article = upload to Commons only
      }
      op = { ...op, caption: photoCap.trim(), setCaption: setCap === null ? null : setCap.trim(), wikidata: wdPref.get(), thank: thankPref.get() };
      if (op.kind === 'slot' && normFile(op.target) === '') return;
      jobState.set(photo.id, 'running');
      const toast = jobToast(`${obs.taxon.name} · photo #${i + 1}`, photo.url);
      const st = t => { toast.set(esc(t)); if (body.isConnected) status(esc(t)); };
      refreshPanels(obsId, 'Working…');
      try {
        // GIFs: measure now, in the background, then decide (MOS:ANIMATION: over the limit → video).
        let gifNote = '';
        if (isGif(photo)) {
          st('Checking GIF length…');
          const g = await gifInfo(photo);
          if (g) gifState.set(photo.id, g);
          const long = !g || g.ms > CONFIG.maxGifSeconds * 1000;
          if (long && g && canConvertGifs()) op.convert = true;
          else if (long && op.kind !== 'upload') {
            op.kind = 'upload';
            gifNote = `<br><span style="color:#d33">This GIF ${g ? `runs ${(g.ms / 1000).toFixed(1)} s` : 'couldn’t be measured'}. MOS:ANIMATION needs animations over ${CONFIG.maxGifSeconds} s to be video, and it couldn’t be converted here, so it went to Commons only; the article wasn’t changed.</span>`;
          }
        }
        const desc = op.caption ? commonsDescription(op.caption) : undefined;
        // Long GIFs are always uploaded as lossless video (never as the GIF), whichever action was chosen.
        const { file, uploaded, video, method, losslessError, gifFile, gifUploaded, encoder, alts } = op.convert
          ? await uploadConvertedGif(obs, photo, st, desc, item?.commonsCat)
          : await uploadToCommons(obs, photo, st, desc, item?.commonsCat);
        const fileLink = `<a href="${esc(commonsUrl(file))}" target="_blank">${esc(file)}</a>`;
        let msg = (uploaded ? 'Uploaded ' : 'Already on Commons: ') + fileLink
          + (video && uploaded && method === 'lossless' ? ' (converted losslessly from the GIF)' : '')
          + (method === 'lossy' ? `<br><span style="color:#ac6600"><b>Lossless encoder was blocked</b> (${esc(losslessError)}), so this is a high-quality lossy conversion (${esc(encoder)}). Original GIF ${gifUploaded ? 'uploaded' : 'already on Commons'}: <a href="${esc(commonsUrl(gifFile))}" target="_blank">${esc(gifFile)}</a></span>` : '');
        const entry = { obsId: obs.id, photoId: photo.id, taxon: obs.taxon.name, file, uploaded, kind: op.kind, conversion: method, gifFile };
        if (uploaded && CONFIG.structuredData) {
          st('Adding structured data on Commons…');
          try {
            await addStructuredData(file, obs, photo, item, op.caption);
            if (gifUploaded) await addStructuredData(gifFile, obs, photo, item, op.caption);
            msg += ' (with structured data)';
          }
          catch (e) { log(e); msg += `<br><span style="color:#d33">Structured data not added: ${esc(e.message || e)}</span>`; }
        }
        if (!art.missing && op.kind !== 'upload') {
          st('Waiting to edit Wikipedia…');
          msg += await withLock(art.title, async () => {
            st('Updating Wikipedia…');
            art = await cachedArticle(art.title, true);
            const before = getInfoboxImage(art.text);
            const hadNoImage = !before || (before.kind === 'none' && !before.image2);
            // Already shown in the article body (this file or an identical copy) and not in the infobox: move it into the
            // infobox (image, or image2 when the main slot is taken), keeping the body caption.
            let r = null;
            const inBox = before && [before.image, before.image2].some(f => f && [file, ...(alts || [])].some(n => normFile(n) === normFile(f)));
            if (op.kind === 'quick' && !uploaded && !inBox) {
              const mv = moveBodyToInfobox(art.text, [file, ...(alts || [])], op.caption);
              if (mv) {
                entry.file = mv.file; entry.moved = true;
                r = { text: mv.text, label: `Moved ${esc(mv.file)} from the article body to the infobox (${mv.slot})${mv.caption ? ', with its caption' : ''}`, summary: 'move', file: mv.file };
              }
            }
            r ||= transform(op, art.text, file);
            entry.article = art.title;
            if (r.text === art.text) return '<br>Article already up to date.';
            const edit = await saveArticle(art, r.text, CONFIG.enSummary(r.file || file, obs.id, r.summary), r.summary === 'move' ? 'WP-IB-MOVE' : r.summary === 'below' ? 'WP-BELOW' : undefined);
            entry.revid = edit.newrevid;
            entry.firstImage = hadNoImage && ['quick', 'below', 'image2', 'slot', 'append'].includes(op.kind);
            entry.action = r.label.replace(/<[^>]+>/g, '').replace(/&[^;]+;/g, '');
            art = await cachedArticle(art.title, true);
            return `<br>${r.label} — <a href="https://en.wikipedia.org/w/index.php?diff=${edit.newrevid}" target="_blank">diff</a>`;
          });
        }
        if (entry.firstImage && CONFIG.clearTalkFlags) msg += await talkStep(entry, st);
        // Wikidata gets the photo chosen for the infobox (never a whole set, never below-infobox / Commons-only).
        if (op.wikidata && ['quick', 'slot', 'append', 'image2'].includes(op.kind)) {
          st('Checking Wikidata…');
          try {
            const w = await addToWikidata(obs.taxon.id, entry.file, obs.id, item?.qid, video ? 'P10' : 'P18');
            msg += '<br>' + w.html;
            entry.wdQ = w.qid; entry.wdClaim = w.claim;
          } catch (e) { log(e); msg += `<br><span style="color:#d33">Wikidata: ${esc(e.message || e)}</span>`; }
        }
        // Thank the observer (optional, once per observation, only after a Wikipedia edit).
        if (entry.revid && op.thank && !activity.all().some(e => String(e.obsId) === String(obs.id) && e.thanked)) {
          st('Thanking the observer on iNaturalist…');
          try { await thankObserver(obs.id, entry.article); entry.thanked = true; msg += '<br>Thanked the observer on iNaturalist.'; }
          catch (e) { log(e); msg += `<br><span style="color:#d33">Thank-you comment not posted: ${esc(e.message || e)}</span>`; }
        }
        const entryId = activity.add(entry);
        if (entry.revid) usedObservers.credit([obs.user]);
        if (entry.revid) { badgeRefresh([obs.id]); wmTaxonSet(obs.id, entry.article); }
        msg += gifNote;
        jobState.set(photo.id, 'done');
        if (entry.revid && arr && !arr.dirty) arr = null;
        toast.done(msg, true, entry.revid || entry.wdClaim || entry.talkRevid ? [['Undo', async () => {
          const t = await undoEntry(entryId);
          if (!art.missing) art = await cachedArticle(art.title, true);
          if (arr && !arr.dirty) arr = null;
          refreshPanels(obsId, esc(t));
          return document.createTextNode(t);
        }]] : []);
        refreshPanels(obsId, `<span style="color:#14866d">${msg}</span>`);
      } catch (e) {
        log(e);
        jobState.set(photo.id, 'error');
        const msg = `<span style="color:#d33">Error: ${esc(e.message || e)}</span>`;
        toast.done(msg, false);
        refreshPanels(obsId, msg);
      }
    };

    render();
  }

  // ---------- Commons file page: button ----------
  // ---------- Commons: image editor (T on any file page) ----------
  // Tone correction and cropping for any JPEG, PNG or GIF on Commons, the same as on queue cards: the edited version
  // goes over the file as a new version (the previous one stays in the file history) with {{Retouched picture}}, or a
  // crop goes into a new "… (cropped)" file. The preview is made from a 1600 px thumbnail; the edit itself from the
  // full-size current version.
  const TONE_KEY = 'inatInfobox.toneSettings';
  const TONE_SLIDER_DEFS = [
    ['strength', 'Strength', 0, 100, 5, v => v + '%'],
    ['cast', 'Colour-cast removal', 0, 100, 5, v => v + '%'],
    ['clip', 'Clipping', 0, 3, 0.1, v => v + '%'],
    ['gamma', 'Midtones', 0.5, 2, 0.05, v => (v > 1 ? 'brighter ' : v < 1 ? 'darker ' : '') + v],
    ['sat', 'Saturation', 0, 200, 5, v => v + '%'],
  ];
  async function commonsEditor(file) {
    const ii = (await commons.get({ action: 'query', titles: 'File:' + file, prop: 'imageinfo', iiprop: 'url|size|mime|user', iiurlwidth: 1600 })).query?.pages?.[0]?.imageinfo?.[0];
    if (!ii) throw new Error('no file information');
    if (!/^image\/(jpeg|png|gif)$/.test(ii.mime)) throw new Error(`${ii.mime} files can't be edited here (JPEG, PNG and GIF only).`);
    const gif = ii.mime === 'image/gif', me = pageCfg('wgUserName');
    const st = { tone: !gif, P: { ...TONE_DEFAULTS, ...(lsGet(TONE_KEY, null) || {}) }, crop: null, previewUrl: null, busy: false };
    const ov = document.createElement('div');
    ov.id = 'inat-ced';
    ov.style.cssText = 'position:fixed;inset:0;z-index:2000;background:rgba(0,0,0,.6);display:flex;align-items:center;justify-content:center;font:14px sans-serif;color:#202122';
    ov.innerHTML = `<div style="background:#fff;border-radius:4px;box-shadow:0 4px 24px rgba(0,0,0,.4);width:min(1200px,96vw);max-height:96vh;display:flex;flex-direction:column;gap:8px;padding:12px 14px;box-sizing:border-box">
      <div style="display:flex;justify-content:space-between;gap:10px;align-items:baseline"><b>Edit ${esc(file)}</b><span style="color:#72777d;font-size:12px">${ii.width}×${ii.height} · ${(ii.size / 1048576).toFixed(1)} MB · uploaded by ${esc(ii.user)}</span></div>
      ${ii.user !== me ? `<div style="background:#fef6e7;border-left:4px solid #ac6600;padding:5px 8px;font-size:12px">The current version is ${esc(ii.user)}'s. Per <a href="https://commons.wikimedia.org/wiki/Commons:Overwriting_existing_files" target="_blank">COM:OVERWRITE</a>, overwrite only for minor, uncontroversial fixes; otherwise use a new file.</div>` : ''}
      <div data-cstage style="position:relative;flex:1 1 auto;min-height:300px;height:62vh;background:#eaecf0;border-radius:3px;overflow:hidden"><img src="${esc(ii.thumburl || ii.url)}" style="position:absolute;inset:0;width:100%;height:100%;object-fit:contain"><div data-cov style="position:absolute;inset:0;pointer-events:none"></div><span data-cmsg style="position:absolute;left:6px;bottom:6px;font:bold 11px sans-serif;background:#ac6600;color:#fff;border-radius:2px;padding:1px 6px;display:none"></span></div>
      <div style="display:flex;gap:6px 16px;flex-wrap:wrap;align-items:center;font-size:12px;color:#54595d;background:#f8f9fa;border:1px solid #eaecf0;border-radius:3px;padding:6px 8px">
        <label style="display:flex;gap:4px;align-items:center;color:#202122"><input type="checkbox" data-ctone ${st.tone ? 'checked' : ''} ${gif ? 'disabled' : ''}><b>Tone correction</b>${gif ? ' (not for GIFs)' : ''}</label>
        ${TONE_SLIDER_DEFS.map(([k, name, min, max, step, f]) => `<label style="display:flex;gap:6px;align-items:center">${name}
          <input type="range" data-tp="${k}" min="${min}" max="${max}" step="${step}" value="${st.P[k]}" style="width:100px" ${gif ? 'disabled' : ''}>
          <span data-tpv="${k}" style="min-width:58px;color:#202122">${f(st.P[k])}</span></label>`).join('')}
        <a href="#" data-creset>reset</a></div>
      <div style="font-size:12px;color:#54595d">Drag an edge of the picture to crop it${ii.mime === 'image/jpeg' ? ' (lossless when tone correction is off)' : gif ? ' (every frame)' : ''}. Esc closes.</div>
      <div style="display:flex;gap:8px;align-items:center;justify-content:flex-end"><span data-cstatus style="margin-right:auto;font-size:12px;color:#54595d"></span>
        <button data-ccancel style="padding:6px 14px;border:1px solid #a2a9b1;border-radius:3px;background:#f8f9fa;cursor:pointer;font-weight:bold">Cancel</button>
        <button data-csave style="padding:6px 14px;border:1px solid #36c;border-radius:3px;background:#36c;color:#fff;cursor:pointer;font-weight:bold">Save</button></div></div>`;
    document.body.append(ov);
    const $ = q => ov.querySelector(q), stage = $('[data-cstage]'), img = stage.querySelector('img'), status = t => { $('[data-cstatus]').textContent = t; };
    const close = () => { if (st.busy) return; ov.remove(); document.removeEventListener('keydown', onKey, true); if (st.previewUrl) URL.revokeObjectURL(st.previewUrl); };
    const onKey = e => { if (e.key === 'Escape') { e.preventDefault(); e.stopPropagation(); close(); } };
    document.addEventListener('keydown', onKey, true);
    $('[data-ccancel]').onclick = close;
    ov.addEventListener('click', e => { if (e.target === ov) close(); });
    const saveLabel = () => { $('[data-csave]').textContent = st.crop?.newFile ? 'Save as a new file' : (st.tone || st.crop) ? 'Save over the file' : 'Save'; $('[data-csave]').disabled = !(st.tone || st.crop); };
    // Tone preview from the thumbnail (the latest settings win).
    let thumb = null, seq = 0, timer = null;
    const preview = (wait = 0) => {
      clearTimeout(timer);
      timer = setTimeout(async () => {
        const my = ++seq, msg = $('[data-cmsg]');
        if (!st.tone) { if (st.previewUrl) { URL.revokeObjectURL(st.previewUrl); st.previewUrl = null; } img.src = ii.thumburl || ii.url; msg.style.display = 'none'; return; }
        msg.style.display = ''; msg.textContent = 'tone-correcting…';
        try {
          thumb ||= request('GET', ii.thumburl || ii.url, { binary: true });
          const t = await toneCorrect((await thumb).slice(0), m => { if (my === seq) msg.textContent = m; }, { ...st.P });
          if (my !== seq || !st.tone) return;
          if (st.previewUrl) URL.revokeObjectURL(st.previewUrl);
          st.previewUrl = URL.createObjectURL(new Blob([t.bytes], { type: t.type }));
          img.src = st.previewUrl; msg.textContent = 'tone-corrected preview';
        } catch (e) { thumb = null; msg.textContent = 'tone correction unavailable: ' + (e.message || e); }
      }, wait);
    };
    $('[data-ctone]').onchange = e => { st.tone = e.target.checked; saveLabel(); preview(); };
    ov.querySelectorAll('[data-tp]').forEach(inp => {
      const f = TONE_SLIDER_DEFS.find(x => x[0] === inp.dataset.tp)[5];
      inp.oninput = () => { st.P[inp.dataset.tp] = +inp.value; $(`[data-tpv="${inp.dataset.tp}"]`).textContent = f(+inp.value); if (st.tone) preview(150); };
      inp.onchange = () => { lsSet(TONE_KEY, st.P); inp.blur(); };
    });
    $('[data-creset]').onclick = e => {
      e.preventDefault(); st.P = { ...TONE_DEFAULTS }; lsSet(TONE_KEY, st.P);
      ov.querySelectorAll('[data-tp]').forEach(inp => { inp.value = st.P[inp.dataset.tp]; $(`[data-tpv="${inp.dataset.tp}"]`).textContent = TONE_SLIDER_DEFS.find(x => x[0] === inp.dataset.tp)[5](st.P[inp.dataset.tp]); });
      if (st.tone) preview();
    };
    // Crop handles, as on queue cards.
    const ovl = $('[data-cov]');
    const box = () => { const W = stage.clientWidth, H = stage.clientHeight, nw = img.naturalWidth, nh = img.naturalHeight; if (!nw || !W) return null; const k = Math.min(W / nw, H / nh); return { x: (W - nw * k) / 2, y: (H - nh * k) / 2, w: nw * k, h: nh * k }; };
    const layout = () => {
      const bx = box();
      if (!bx) return;
      const r = st.crop || { x0: 0, y0: 0, x1: 1, y1: 1 }, cut = !!st.crop;
      const L = bx.x + r.x0 * bx.w, T = bx.y + r.y0 * bx.h, R = bx.x + r.x1 * bx.w, B = bx.y + r.y1 * bx.h;
      const shade = (l, t, w, h) => `<div style="position:absolute;left:${l}px;top:${t}px;width:${Math.max(0, w)}px;height:${Math.max(0, h)}px;background:rgba(0,0,0,.55)"></div>`;
      const bar = (e, l, t, w, h, cur) => `<div data-ch="${e}" style="position:absolute;left:${l}px;top:${t}px;width:${w}px;height:${h}px;cursor:${cur};pointer-events:auto;display:flex;align-items:center;justify-content:center"><div style="${e === 'l' || e === 'r' ? 'width:4px;height:40px;max-height:60%' : 'height:4px;width:40px;max-width:60%'};background:#fff;border:1px solid #000;border-radius:2px"></div></div>`;
      ovl.innerHTML = (cut ? shade(bx.x, bx.y, bx.w, T - bx.y) + shade(bx.x, B, bx.w, bx.y + bx.h - B) + shade(bx.x, T, L - bx.x, B - T) + shade(R, T, bx.x + bx.w - R, B - T)
          + `<div style="position:absolute;left:${L}px;top:${T}px;width:${R - L}px;height:${B - T}px;outline:1px dashed #fff;box-shadow:0 0 0 1px rgba(0,0,0,.6)"></div>` : '')
        + bar('l', L - 8, T, 16, B - T, 'ew-resize') + bar('r', R - 8, T, 16, B - T, 'ew-resize') + bar('t', L, T - 8, R - L, 16, 'ns-resize') + bar('b', L, B - 8, R - L, 16, 'ns-resize')
        + (cut ? `<span style="position:absolute;right:6px;bottom:6px;font:bold 11px sans-serif;background:${st.crop.newFile ? '#6b4ba1' : '#14866d'};color:#fff;border-radius:2px;padding:1px 6px;pointer-events:auto">crop ${Math.round((r.x1 - r.x0) * ii.width)}×${Math.round((r.y1 - r.y0) * ii.height)} · ${st.crop.newFile ? 'new file' : 'over the file'} <span data-cnew style="cursor:pointer;margin-left:4px;text-decoration:underline">${st.crop.newFile ? 'overwrite instead' : 'new file instead'}</span> <span data-cundo title="Undo the crop" style="cursor:pointer;margin-left:4px">×</span></span>` : '');
      ovl.querySelector('[data-cundo]')?.addEventListener('click', e => { e.stopPropagation(); st.crop = null; layout(); saveLabel(); });
      ovl.querySelector('[data-cnew]')?.addEventListener('click', e => { e.stopPropagation(); st.crop.newFile = !st.crop.newFile; layout(); saveLabel(); });
      ovl.querySelectorAll('[data-ch]').forEach(h => h.addEventListener('pointerdown', e => {
        e.preventDefault(); e.stopPropagation();
        const edge = h.dataset.ch, b0 = box(), sr = stage.getBoundingClientRect(), cur = { ...(st.crop || { x0: 0, y0: 0, x1: 1, y1: 1 }) };
        const move = ev => {
          const fx = Math.min(1, Math.max(0, (ev.clientX - sr.left - b0.x) / b0.w)), fy = Math.min(1, Math.max(0, (ev.clientY - sr.top - b0.y) / b0.h));
          if (edge === 'l') cur.x0 = Math.min(fx, cur.x1 - 0.05); else if (edge === 'r') cur.x1 = Math.max(fx, cur.x0 + 0.05);
          else if (edge === 't') cur.y0 = Math.min(fy, cur.y1 - 0.05); else cur.y1 = Math.max(fy, cur.y0 + 0.05);
          st.crop = { ...cur }; layout();
        };
        const up = () => {
          window.removeEventListener('pointermove', move, true); window.removeEventListener('pointerup', up, true);
          if (st.crop && st.crop.x0 < 0.003 && st.crop.y0 < 0.003 && st.crop.x1 > 0.997 && st.crop.y1 > 0.997) st.crop = null;
          layout(); saveLabel();
        };
        window.addEventListener('pointermove', move, true); window.addEventListener('pointerup', up, true);
      }));
    };
    img.addEventListener('load', layout);
    new ResizeObserver(layout).observe(stage);
    saveLabel();
    if (st.tone) preview();
    $('[data-csave]').onclick = async () => {
      if (st.busy || !(st.tone || st.crop)) return;
      st.busy = true;
      ov.querySelectorAll('button,input').forEach(b => (b.disabled = true));
      IFACE = 'Commons editor interface';
      try {
        const r = await retouchCommonsFile(file, ii.url, status, { tone: st.tone ? { ...st.P } : null, crop: st.crop, general: true });
        status('');
        $('[data-cstatus]').innerHTML = `Saved${r.html.replace(/<br>/g, ' ')}. Reloading…`;
        const goTo = r.newFile ? commonsUrl(r.file) : location.href.split('#')[0];
        setTimeout(() => { if (r.newFile) location.href = goTo; else location.reload(); }, 1500);
      } catch (e) {
        st.busy = false;
        ov.querySelectorAll('button,input').forEach(b => (b.disabled = false));
        $('[data-cstatus]').innerHTML = `<span style="color:#d33">Not saved: ${esc(e.message || e)}</span>`;
      }
    };
  }
  async function commonsPage() {
    await domReady();
    if (pageCfg('wgNamespaceNumber') !== 6) return;
    const file = pageCfg('wgTitle');
    document.addEventListener('keydown', e => {
      if (e.key !== 't' || e.ctrlKey || e.metaKey || e.altKey || e.repeat) return;
      if (/^(input|textarea|select)$/i.test(e.target.tagName) || e.target.isContentEditable || document.getElementById('inat-ced')) return;
      e.preventDefault();
      commonsEditor(file).catch(err => alert('Image editor: ' + (err.message || err)));
    });
    const cats = [...document.querySelectorAll('#mw-normal-catlinks li > a[href*="Category:"]')]
      .map(a => a.textContent.trim());
    log('file:', file, 'visible categories:', cats);
    if (!file || !cats.length) return;
    const bar = document.createElement('div');
    bar.style.cssText = 'margin:8px 0;display:flex;gap:8px;flex-wrap:wrap;';
    for (const cat of cats) {
      const a = document.createElement('a');
      a.href = enUrl(cat) + '?' + PARAM + '=' + encodeURIComponent(file);
      a.textContent = `Set as enwiki infobox image → ${cat}`;
      if (CONFIG.openInNewTab) a.target = '_blank';
      a.style.cssText = 'background:#36c;color:#fff;padding:6px 12px;border-radius:2px;font-weight:bold;text-decoration:none;';
      bar.append(a);
    }
    (document.getElementById('firstHeading') || document.querySelector('h1'))?.after(bar);
  }

  // ---------- Wikipedia: photo dialog beside a taxobox ----------
  // Hover the infobox on a taxon article: a dialog opens to its left (below it if there's no room), with photos of the taxon
  // from iNaturalist (iNaturalist's selected photos first) and from its Commons category, and the two-slot editor.

  // Taxon name from the taxobox itself: taxon=, else genus + species, else binomial, else the article title.
  // The scientific name the infobox gives, for matching an iNaturalist taxon by name, and whether the article is about a
  // species or lower. An undescribed species ("aff. smithi 'Three Kings'", "sp.") has no name to match: '' (no fallback
  // to the genus, whose observations would include every species in it).
  const EPITHET = /^[a-z][a-z-]*$/;
  function infoboxTaxonSpec(text, title) {
    // A disambiguated title ("Lessertia (spider)") means the name is shared with another taxon ("Lessertia", the plant
    // genus, is the only Lessertia on iNaturalist): a name match can't tell them apart, so only Wikidata's ID is used.
    if (/\s\([^)]*\)$/.test(title)) return { name: '', speciesLevel: true };
    const ib = findInfobox(text);
    const tpl = (ib?.template || '').toLowerCase().replace(/_/g, ' ');
    const v = n => { const p = ib?.params.find(x => x.name === n); return p ? stripComments(p.value).replace(/'''?|''/g, '').trim() : ''; };
    const speciesBox = /^(speciesbox|subspeciesbox|infraspeciesbox)$/.test(tpl);
    const ok = name => {
      const w = name.split(/\s+/);
      return /^[A-Z][a-z-]+$/.test(w[0]) && w.slice(1).filter(x => !/^(var\.|subsp\.|f\.)$/.test(x)).every(x => EPITHET.test(x)) ? name.replace(/\s+(var\.|subsp\.|f\.)\s+/g, ' ') : '';
    };
    if (speciesBox) {
      if (v('taxon')) { const n = ok(v('taxon')); return { name: n.includes(' ') ? n : '', speciesLevel: true }; }
      if (v('genus') && v('species')) {
        const n = ok(`${v('genus')} ${v('species')}${v('subspecies') ? ' ' + v('subspecies') : v('variety') ? ' ' + v('variety') : ''}`);
        // A binomial that says something else ("Mokopirirakau 'Cupola'" beside species = granulatus): the article is
        // about a form the infobox's species doesn't pin down, so no name match.
        const bin = v('binomial').replace(/\s+/g, ' ');
        if (bin && n && bin.toLowerCase() !== n.toLowerCase()) return { name: '', speciesLevel: true };
        return { name: n, speciesLevel: true };
      }
      return { name: '', speciesLevel: true };
    }
    if (v('binomial')) return { name: ok(v('binomial')), speciesLevel: true };
    // {{Automatic taxobox}} with a one-word taxon is only about that genus (or higher) when the article is: its title is
    // the taxon and it names no species. "Powelliphanta 'Anatoki Range'" or "Tātahi skink" with taxon = the genus are
    // undescribed or informally named species: no name to match.
    const base = title.replace(/\s*\(.*\)$/, '');
    if (v('taxon')) {
      const n = ok(v('taxon'));
      if (n && !n.includes(' ') && (v('species_text') || v('species') || v('binomial') || base.toLowerCase() !== n.toLowerCase())) return { name: '', speciesLevel: true };
      return { name: n, speciesLevel: n.includes(' ') };
    }
    const t = ok(base);
    return { name: t, speciesLevel: t.includes(' ') };
  }
  const infoboxTaxonName = (text, title) => infoboxTaxonSpec(text, title).name;
  // Articles about a population, form, hybrid or breed within a taxon ("Crawl Cay boa": short description "Dwarf Boa
  // imperator population", infobox taxon = Boa imperator): any photo of the taxon would misrepresent them.
  const NOT_A_TAXON_RE = /\b(populations?|subpopulations?|forms?|morphs?|ecotypes?|race|hybrids?|breeds?|cultivars?|strains?|landraces?|locality)\b/i;
  function aboutPartOfTaxon(text) {
    const sd = /\{\{\s*short description\s*\|([^}]*)\}\}/i.exec(text)?.[1] || '';
    return NOT_A_TAXON_RE.test(sd) && !/\b(species|subspecies|genus)\b/i.test(sd.replace(NOT_A_TAXON_RE, '')) ? sd.trim() : '';
  }
  // A name match is accepted only at a matching level: a species article never takes a genus (or higher) taxon.
  const rankFits = (taxon, speciesLevel) => !speciesLevel || (taxon.rank_level ?? 99) <= 10;
  // An article titled with a common name ("Cupola gecko") is accepted for a name match only if iNaturalist lists that
  // name for the taxon (any language): otherwise the article may be about a form or population within it.
  const titleBase = title => title.replace(/\s*\(.*\)$/, '').trim().toLowerCase();
  // A title that is itself a scientific name ("Trachylepis makalowodei" for iNaturalist's "Trachylepis makolowodei")
  // fits when the genus is the same and each epithet differs by at most two letters: a spelling variant, not a
  // different taxon. Common-name titles must be one of iNaturalist's names for the taxon.
  const editDistance = (a, b) => {
    const d = Array.from({ length: b.length + 1 }, (_, j) => j);
    for (let i = 1; i <= a.length; i++) {
      let prev = d[0]; d[0] = i;
      for (let j = 1; j <= b.length; j++) { const tmp = d[j]; d[j] = Math.min(d[j] + 1, d[j - 1] + 1, prev + (a[i - 1] === b[j - 1] ? 0 : 1)); prev = tmp; }
    }
    return d[b.length];
  };
  const SCI_TITLE = /^[a-z][a-z-]+( [a-z-]+){1,2}$/;
  const sameEpithet = (a, b) => a.trim().split(/\s+/).pop().toLowerCase() === b.trim().split(/\s+/).pop().toLowerCase();
  const titleFits = (taxon, title) => {
    const t = titleBase(title), n = taxon.name.toLowerCase();
    if (n === t || (taxon.names || []).some(x => String(x.name).toLowerCase() === t)) return true;
    if (SCI_TITLE.test(t) && /^[A-Z][a-z-]+ [a-z]/.test(title.trim())) {
      const a = t.split(' '), b = n.split(' ');
      return a.length === b.length && a[0] === b[0] && a.slice(1).every((w, i) => editDistance(w, b[i + 1]) <= 2);
    }
    return false;
  };

  async function resolveArticleTaxon(art, title) {
    const spec = infoboxTaxonSpec(art.text, title);
    const out = { qid: art.qid, commonsCat: null, inatId: null, via: null, name: spec.name, speciesLevel: spec.speciesLevel };
    if (art.qid) {
      try {
        const e = (await wd.get({ action: 'wbgetentities', ids: art.qid, props: 'claims' })).entities[art.qid];
        const val = p => e?.claims?.[p]?.[0]?.mainsnak?.datavalue?.value;
        out.commonsCat = val('P373') || null;
        if (val('P3151')) { out.inatId = String(val('P3151')); out.via = 'wikidata'; }
      } catch (err) { log('Wikidata lookup failed', err); }
    }
    if (!out.inatId && out.name) {
      const r = await request('GET', `https://api.inaturalist.org/v1/taxa?q=${encodeURIComponent(out.name)}&per_page=10&is_active=true`);
      const hit = (r.results || []).find(t => t.name.toLowerCase() === out.name.toLowerCase() && rankFits(t, spec.speciesLevel));
      let fits = hit && titleFits(hit, title);
      if (hit && !fits) fits = titleFits((await request('GET', `https://api.inaturalist.org/v1/taxa/${hit.id}?all_names=true`)).results?.[0] || hit, title);
      if (hit && fits) { out.inatId = String(hit.id); out.via = 'name'; }
      else if (hit) out.nameMismatch = hit.name;
    }
    if (out.inatId) out.taxon = (await request('GET', `https://api.inaturalist.org/v1/taxa/${out.inatId}`)).results[0];
    // An ID iNaturalist has replaced: follow it for a change of rank or genus (same last epithet); a merge into a
    // differently named species leaves the article without a taxon (its photos would be of that other species).
    if (out.taxon && out.taxon.is_active === false) {
      const next = out.taxon.current_synonymous_taxon_ids || [];
      const nt = next.length === 1 ? (await request('GET', `https://api.inaturalist.org/v1/taxa/${next[0]}`)).results?.[0] : null;
      if (nt && sameEpithet(out.taxon.name, nt.name)) { out.replaced = out.taxon.name; out.inatId = String(nt.id); out.taxon = nt; }
      else { out.merged = `${out.taxon.name} → ${nt?.name || 'several taxa'}`; out.inatId = null; out.taxon = null; }
    }
    if (!out.commonsCat) out.commonsCat = out.taxon?.name || out.name;
    return out;
  }


  // ---------- hybrids, cultivars and other taxa ----------
  // A hybrid's photo never goes on a parent species' article, and a species' photo never goes on a hybrid's article.
  const HYBRID_MARK = /×|&times;|\bx\b(?=\s+['"‘(]?[A-Za-z])|\bhybrids?\b|\bnotho(species|subsp)/i;
  const isHybridTaxon = t => !!t && (t.rank === 'hybrid' || /×/.test(t.name || ''));
  function articleIsHybrid(art) {
    if (/×|&times;/.test(art.title || '')) return true;
    const text = art.text || '';
    if (/\{\{\s*hybridbox/i.test(text)) return true;
    const ib = findInfobox(text);
    const v = n => stripComments(ib?.params.find(x => x.name === n)?.value || '');
    return ['taxon', 'species', 'binomial'].some(n => /×|&times;|^\s*x\s|\sx\s/.test(v(n)));
  }
  // Why a Commons file looks like a different taxon from the article's, or null: a hybrid on a non-hybrid article (or
  // the reverse), a named cultivar, or another species of the same genus named in the file name.
  function fileTaxonConflict(file, taxonName, artHybrid) {
    const name = String(file).replace(/\.[a-z0-9]{2,5}$/i, '').replace(/_/g, ' ');
    const fileHybrid = HYBRID_MARK.test(name);
    if (fileHybrid && !artHybrid) return 'a hybrid';
    if (!fileHybrid && artHybrid && taxonName && /^[A-Z][a-z]+ [a-z]/.test(name) && !name.includes(taxonName.replace(/\s*×\s*/, ' '))) return 'not this hybrid';
    if (/['‘’][A-Z][^'‘’]{1,40}['‘’]|\bcv\.|\bcultivar\b/.test(name)) return 'a cultivar';
    const [g, ep] = String(taxonName || '').replace(/\s*×\s*/, ' ').split(/\s+/);
    if (g && ep) {
      for (const m of name.matchAll(new RegExp(`\\b${g.replace(/[^A-Za-z]/g, '')}\\s+([a-z]{3,})\\b`, 'g'))) {
        if (m[1] !== ep && !/^(sp|spp|species|var|subsp|ssp|and|in|at|on|with|from)$/.test(m[1])) return `${g} ${m[1]}`;
      }
    }
    return null;
  }

  // "2048×1365" from an iNaturalist photo record (its stored original size), or ''.
  const photoDims = p => p?.original_dimensions?.width ? `${p.original_dimensions.width}×${p.original_dimensions.height}` : '';
  const photoPixels = p => (p?.original_dimensions?.width || 0) * (p?.original_dimensions?.height || 0);

  const normalizeTaxonPhoto = p => ({
    id: p.id, license_code: p.license_code, attribution_name: p.attribution_name, original_dimensions: p.original_dimensions,
    url: (p.square_url || p.medium_url || p.url || '').replace(/\/(medium|small|large|original)\./, '/square.'),
  });

  // Find the observation a selected taxon photo belongs to (it is usually among the most-faved observations).
  async function observationForPhoto(taxonId, photoId) {
    for (let page = 1; page <= 3; page++) {
      const r = await request('GET', `https://api.inaturalist.org/v1/observations?taxon_id=${taxonId}&photo_license=cc0,cc-by,cc-by-sa&order_by=votes&per_page=200&page=${page}`);
      const o = (r.results || []).find(x => (x.photos || []).some(p => p.id === photoId));
      if (o) return o;
      if (!r.results || r.results.length < 200) break;
    }
    return null;
  }

  async function wikiTaxonDialog() {
    await domReady();
    if (pageCfg('wgNamespaceNumber') !== 0 || pageCfg('wgAction') !== 'view') return;
    if (pageCfg('wgRevisionId') && pageCfg('wgCurRevisionId') && pageCfg('wgRevisionId') !== pageCfg('wgCurRevisionId')) return;   // old revision
    const box = document.querySelector('#mw-content-text table.infobox.biota') || document.querySelector('#mw-content-text .infobox');
    if (!box) return;
    const title = String(pageCfg('wgPageName') || '').replace(/_/g, ' ');
    let art = await loadArticle(title);
    if (art.missing) return;
    if (!findInfobox(art.text)) { if (findAnyInfobox(art.text)) wikiAnyInfoboxDrag(art, box); return; }
    log('taxobox found on', art.title);

    // ---- state ----
    let tx = null, loadErr = null, tab = 'inat', researchOnly = true, busy = false;
    const inat = { photos: [], page: 0, done: false, loading: false };
    const cm = { files: [], loading: false, subcats: null, subLoaded: false, used: new Set() };
    let cands = [];          // drag sources: { type: 'inat', photo, obs?, taxonPhoto? } | { type: 'commons', file, caption, width, height, thumb }
    let slots = null, dirty = false;
    const freshSlots = () => { const a = readArrangement(art.text); return a && a.mode === 'slots' ? { image: a.slots.image && { ...a.slots.image }, image2: a.slots.image2 && { ...a.slots.image2 } } : null; };
    slots = freshSlots();

    // ---- dialog element, placed beside the infobox (never over it, so links under the cursor stay clickable) ----
    const dlg = document.createElement('div');
    dlg.dataset.inatInfoboxPanel = '1';
    dlg.style.cssText = 'position:absolute;z-index:100;display:none;background:#fff;color:#202122;border:1px solid #a2a9b1;border-radius:4px;'
      + 'box-shadow:0 2px 12px rgba(0,0,0,.25);font:13px/1.4 sans-serif;box-sizing:border-box';
    document.body.append(dlg);
    const placeDlg = () => {
      unfix(dlg);
      const r = box.getBoundingClientRect(), sx = scrollX, sy = scrollY;
      const room = r.left - 16;
      if (room >= 300) {
        const w = Math.min(440, room);
        Object.assign(dlg.style, { width: w + 'px', left: (sx + r.left - w - 10) + 'px', top: (sy + r.top) + 'px' });
      } else {                                   // narrow window: under the infobox
        const w = Math.max(300, Math.min(440, r.width));
        Object.assign(dlg.style, { width: w + 'px', left: (sx + Math.max(8, r.right - w)) + 'px', top: (sy + r.bottom + 8) + 'px' });
      }
    };

    let showT = null, hideT = null, opened = false, pinned = false;   // pinned: opened by dragging a body image; stays until closed
    const show = () => {
      clearTimeout(hideT);
      if (dlg.style.display !== 'none') return;
      pinned = false;
      placeDlg();
      dlg.style.display = 'block';
      if (!opened) { opened = true; load(); }
      render();
    };
    const hideSoon = () => { clearTimeout(showT); clearTimeout(hideT); hideT = setTimeout(() => { if (!busy && !pinned) dlg.style.display = 'none'; }, 450); };
    // Open beside a dragged body image, so its slots are in reach without scrolling to the infobox.
    const showBeside = img => {
      clearTimeout(hideT); clearTimeout(showT);
      pinned = true;
      dlg.style.display = 'block';
      if (!opened) { opened = true; load(); }
      render();
      placeBeside(dlg, img, 300, 440);
    };
    box.addEventListener('mouseenter', () => { clearTimeout(hideT); showT = setTimeout(show, 350); });
    box.addEventListener('mouseleave', hideSoon);
    dlg.addEventListener('mouseenter', () => { clearTimeout(hideT); clearTimeout(showT); });
    dlg.addEventListener('mouseleave', hideSoon);
    addEventListener('resize', () => { if (dlg.style.display !== 'none' && dlg.style.position !== 'fixed') placeDlg(); });

    // ---- data ----
    async function load() {
      try {
        tx = await resolveArticleTaxon(art, title);
        render();
        if (tx.inatId) loadInat();
        loadCommons();
      } catch (e) { loadErr = e.message || String(e); render(); }
    }
    async function loadInat(reset) {
      if (!tx?.inatId || inat.loading) return;
      if (reset) Object.assign(inat, { photos: [], page: 0, done: false });
      if (inat.done) return;
      inat.loading = true; render();
      try {
        if (inat.page === 0) {
          // iNaturalist's selected photos for the taxon come first.
          for (const tp of tx.taxon?.taxon_photos || []) {
            if (tp.photo?.license_code in LICENSES && !blocked.byAttribution(tp.photo)) inat.photos.push({ type: 'inat', photo: normalizeTaxonPhoto(tp.photo), taxonPhoto: true, label: tx.taxon.name, taxon: tx.taxon });
          }
        }
        inat.page++;
        const r = await request('GET', `https://api.inaturalist.org/v1/observations?taxon_id=${tx.inatId}&photo_license=cc0,cc-by,cc-by-sa`
          + `&quality_grade=${researchOnly ? 'research' : 'research,needs_id'}&order_by=votes&per_page=30&page=${inat.page}`);
        const seen = new Set(inat.photos.map(c => c.photo.id));
        for (const o of r.results || []) {
          if (!obsCache.has(String(o.id))) { obsCache.set(String(o.id), Promise.resolve(trimObs(o))); capMap(obsCache, CACHE_CAP.obs); }
          const ops = o.observation_photos?.length ? [...o.observation_photos].sort((a, b) => a.position - b.position).map(x => x.photo) : (o.photos || []);
          for (const p of ops) {
            if (!(p.license_code in LICENSES)) continue;
            const prev = inat.photos.find(c => c.photo.id === p.id);
            if (prev) { prev.obs ||= o; continue; }          // a selected photo whose observation just turned up
            if (seen.has(p.id)) continue;
            if (o.taxon && isHybridTaxon(o.taxon) !== artHybrid) continue;     // hybrid ↔ non-hybrid article
            if (blocked.of(o.user)) continue;                                   // blocked observer
            inat.photos.push({ type: 'inat', photo: p, obs: o, label: o.taxon?.name || tx.taxon.name, taxon: o.taxon });
          }
        }
        if (!r.results || r.results.length < 30) inat.done = true;
        if (inat.page === 1) await featuredObservations();
      } catch (e) { log(e); inat.error = e.message || String(e); }
      inat.loading = false; render();
    }
    // Selected photos whose observation the first page didn't return (often a Needs ID or older, unfaved one): one
    // more request finds those observations, so each selected photo gets its observation's license, observer and
    // place, and the observation's other compatible photos are listed right after it.
    async function featuredObservations() {
      const orphans = inat.photos.filter(c => c.taxonPhoto && !c.obs);
      if (!orphans.length) return;
      const want = new Set(orphans.map(c => String(c.photo.id)));
      const r = await request('GET', `https://api.inaturalist.org/v1/observations?taxon_id=${tx.inatId}&photo_license=cc0,cc-by,cc-by-sa`
        + `${researchOnly ? '&quality_grade=needs_id,casual' : ''}&order_by=votes&per_page=200`).catch(e => { log('selected photos’ observations', e); return null; });
      for (const o of r?.results || []) {
        const ops = o.observation_photos?.length ? [...o.observation_photos].sort((a, b) => a.position - b.position).map(x => x.photo) : (o.photos || []);
        if (!ops.some(p => want.has(String(p.id)))) continue;
        if (!obsCache.has(String(o.id))) { obsCache.set(String(o.id), Promise.resolve(trimObs(o))); capMap(obsCache, CACHE_CAP.obs); }
        const off = blocked.of(o.user) || (o.taxon && isHybridTaxon(o.taxon) !== artHybrid);
        const extra = [];
        let at = -1;
        for (const p of ops) {
          const i = inat.photos.findIndex(c => c.photo.id === p.id);
          if (i >= 0) {
            const c = inat.photos[i];
            c.obs ||= o;
            if (off || !(p.license_code in LICENSES)) c.gone = true;    // license changed since, or blocked observer
            else { c.photo.license_code = p.license_code; at = Math.max(at, i); }
            continue;
          }
          if (!off && p.license_code in LICENSES) extra.push({ type: 'inat', photo: p, obs: o, label: o.taxon?.name || tx.taxon.name, taxon: o.taxon });
        }
        if (at >= 0) inat.photos.splice(at + 1, 0, ...extra);
      }
      for (let i = inat.photos.length - 1; i >= 0; i--) if (inat.photos[i].gone) inat.photos.splice(i, 1);
    }
    async function categoryFiles(cat, limit = 50) {
      const r = await commons.get({ action: 'query', generator: 'categorymembers', gcmtitle: 'Category:' + cat, gcmtype: 'file', gcmlimit: limit,
        prop: 'imageinfo', iiprop: 'url|size|mime', iiurlwidth: 240 });
      const pages = (r.query?.pages || []).filter(p => p.imageinfo && /^(image|video)\//.test(p.imageinfo[0].mime || ''));
      // File captions (structured data), 50 per request
      const caps = {};
      for (let k = 0; k < pages.length; k += 50) {
        const ids = pages.slice(k, k + 50).map(p => 'M' + p.pageid).join('|');
        try {
          const e = await commons.get({ action: 'wbgetentities', ids, props: 'labels', languages: 'en' });
          for (const [id, ent] of Object.entries(e.entities || {})) caps[id] = ent.labels?.en?.value || '';
        } catch (err) { log('captions failed', err); }
      }
      return pages.map(p => ({ type: 'commons', file: p.title.replace(/^File:/, ''), caption: caps['M' + p.pageid] || '',
        thumb: p.imageinfo[0].thumburl, width: p.imageinfo[0].width, height: p.imageinfo[0].height, label: p.title.replace(/^File:/, ''), from: cat }));
    }
    // Commons files of hybrids, cultivars or other species (by file name) are left out; the count is shown.
    const artHybrid = articleIsHybrid(art);
    function keepFiles(files) {
      const out = [];
      for (const f of files) {
        const why = fileTaxonConflict(f.file, tx.taxon?.name || tx.name || art.title, artHybrid);
        if (why) cm.hidden = (cm.hidden || 0) + 1; else out.push(f);
      }
      return out;
    }
    async function loadCommons() {
      cm.loading = true; render();
      try {
        const used = await en.get({ action: 'query', prop: 'images', titles: art.title, imlimit: 500 });
        for (const im of used.query.pages[0]?.images || []) cm.used.add(normFile(im.title));
        cm.files = keepFiles((await categoryFiles(tx.commonsCat)).filter(f => !cm.used.has(normFile(f.file))));
        { const maps = cm.files.length ? await mapFiles(cm.files.map(f => f.file)).catch(() => new Set()) : new Set();
          // Maps by description or caption too (file pages, 50 a request).
          const rest = cm.files.filter(f => !maps.has(f.file));
          const texts = rest.length ? await commonsFileTexts(rest.map(f => 'File:' + f.file)).catch(e => { log('map descriptions', e); return new Map(); }) : new Map();
          for (const f of rest) if (describesMap(texts.get('File:' + f.file), f.caption)) maps.add(f.file);
          cm.hidden = (cm.hidden || 0) + cm.files.filter(f => maps.has(f.file)).length; cm.files = cm.files.filter(f => !maps.has(f.file)); }
        const sc = await commons.get({ action: 'query', list: 'categorymembers', cmtitle: 'Category:' + tx.commonsCat, cmtype: 'subcat', cmlimit: 50 });
        cm.subcats = (sc.query?.categorymembers || []).map(c => c.title.replace(/^Category:/, ''));
      } catch (e) { log(e); cm.error = e.message || String(e); }
      cm.loading = false; render();
    }
    async function loadSubcats() {
      cm.loading = true; render();
      try {
        for (const c of cm.subcats.slice(0, 15)) {
          let files = keepFiles((await categoryFiles(c, 30)).filter(f => !cm.used.has(normFile(f.file)) && !cm.files.some(x => x.file === f.file)));
          { const maps = files.length ? await mapFiles(files.map(f => f.file)).catch(() => new Set()) : new Set(); cm.hidden = (cm.hidden || 0) + files.filter(f => maps.has(f.file)).length; files = files.filter(f => !maps.has(f.file)); }
          cm.files.push(...files);
          render();
        }
        cm.subLoaded = true;
      } catch (e) { log(e); cm.error = e.message || String(e); }
      cm.loading = false; render();
    }

    // ---- rendering ----
    const inputCss = 'width:100%;box-sizing:border-box;padding:3px;border:1px solid #a2a9b1;border-radius:2px;font:11px monospace';
    const sm = 'padding:0 6px;border:1px solid #a2a9b1;border-radius:2px;background:#fff;cursor:pointer;font:11px sans-serif';
    const candThumb = c => c.type === 'commons' ? c.thumb : (isGif(c.photo) ? c.photo.url : c.photo.url.replace('/square.', '/medium.'));
    const slotImg = it => it.cand ? candThumb(it.cand) : thumb(it.file, 240);
    function slotTile(k) {
      const it = slots[k], label = k === 'image' ? 'Main image' : 'Second image (image2)';
      if (!it) return `<div data-wslot="${k}" style="padding:14px 8px;border:2px dashed #a2a9b1;border-radius:3px;text-align:center;color:#54595d;font-size:12px">${label} (empty): drop a photo here</div>`;
      return `<div data-wslot="${k}" style="background:#fff;border:2px solid ${it.cand || it.fromBody ? '#36c' : '#c8ccd1'};border-radius:3px;padding:3px">
        <div style="font-size:10px;color:#54595d;margin-bottom:2px">${label}${it.cand ? ` · <b style="color:#36c">new, from ${it.cand.type === 'commons' ? 'Commons' : 'iNaturalist'}</b>` : it.fromBody ? ' · <b style="color:#36c">moved from the article body</b>' : ''}</div>
        <img src="${esc(slotImg(it))}" style="max-width:100%;max-height:170px;display:block;margin:auto">
        <div style="font-size:10px;color:#54595d;word-break:break-all">${esc(it.cand ? it.cand.label : it.file)}</div>
        <input data-wcap="${k}" value="${esc(it.caption || '')}" placeholder="Caption" style="${inputCss};margin-top:2px">
        <div style="display:flex;gap:3px;justify-content:flex-end;margin-top:2px">
          <button data-wswap title="Swap the two images" style="${sm}">⇅</button><button data-wrm="${k}" title="Remove this image" style="${sm}">×</button>
        </div></div>`;
    }
    // iNaturalist's selected photos first; then most faves on the observation; equal faves: highest resolution first.
    const sortInat = list => list.map((c, i) => [c, i]).sort(([a, i], [b, j]) =>
      (killers.of(a.obs?.user) ? 1 : 0) - (killers.of(b.obs?.user) ? 1 : 0)
      || (b.taxonPhoto ? 1 : 0) - (a.taxonPhoto ? 1 : 0)
      || photoPixels(b.photo) - photoPixels(a.photo)
      || (b.obs?.faves_count || 0) - (a.obs?.faves_count || 0)
      || i - j).map(([c]) => c);
    function candGrid(list, emptyText) {
      if (!list.length) return `<div style="color:#54595d;font-size:12px;padding:6px 0">${emptyText}</div>`;
      return `<div style="display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:5px">${list.map(c => {
        const i = cands.push(c) - 1;
        const link = c.type === 'commons' ? commonsUrl(c.file) : c.obs ? `https://www.inaturalist.org/observations/${c.obs.id}` : `https://www.inaturalist.org/photos/${c.photo.id}`;
        return `<div style="border:1px solid #c8ccd1;border-radius:3px;padding:2px;text-align:center;position:relative">
          ${c.taxonPhoto ? '<span title="Selected by iNaturalist for this taxon" style="position:absolute;top:3px;left:3px;background:#74ac00;color:#fff;font:bold 10px sans-serif;padding:0 4px;border-radius:2px">★</span>' : ''}
          <img data-wdrag="${i}" draggable="true" src="${esc(candThumb(c))}" ${killers.of(c.obs?.user) ? `title="${esc(c.obs.user.login)} is tagged as having killed animals (observation ${esc(killers.of(c.obs.user).obs)})" ` : ''}style="width:100%;height:80px;object-fit:cover;cursor:grab;${killers.of(c.obs?.user) ? KILL_STYLE : ''}">
          <div style="font-size:10px;line-height:1.2;color:#202122;overflow:hidden;text-overflow:ellipsis;white-space:nowrap" title="${esc(c.label)}">${c.type === 'inat' ? `<i>${esc(c.label)}</i>` : esc(c.label)}</div>
          <div style="font-size:10px;color:#54595d">${c.type === 'inat' ? esc(c.photo.license_code) + (photoDims(c.photo) ? ' · ' + photoDims(c.photo) : '') + (isGif(c.photo) ? ' · GIF' : '') + (c.obs?.faves_count ? ` · <span title="Faves on the observation">★${c.obs.faves_count}</span>` : '') : `${c.width}×${c.height}`} · <a href="${esc(link)}" target="_blank">open</a></div>
        </div>`;
      }).join('')}</div>`;
    }
    function render(statusHtml) {
      if (dlg.style.display === 'none' && !statusHtml) return;
      const keepStatus = statusHtml ?? dlg.querySelector('[data-ws]')?.innerHTML ?? '';
      cands = [];
      const head = `<div style="display:flex;align-items:center;padding:6px 10px;background:#eaecf0;font-weight:bold;border-radius:4px 4px 0 0">
        <span style="flex:1">Infobox images${tx?.taxon ? ` · <a href="https://www.inaturalist.org/taxa/${tx.taxon.id}" target="_blank"><i>${esc(tx.taxon.name)}</i></a> <span style="font-weight:normal;color:#54595d">(${esc(tx.taxon.rank)})</span>` : ''}</span>
        <span data-wclose style="cursor:pointer;padding:0 4px" title="Close">×</span></div>`;
      let notes = '';
      if (loadErr) notes += `<div style="color:#d33">Error: ${esc(loadErr)}</div>`;
      else if (!tx) notes += '<div style="color:#54595d">Finding the taxon…</div>';
      else if (!tx.inatId) notes += `<div style="background:#fef6e7;padding:4px 6px;border-radius:2px">No iNaturalist taxon found for “${esc(tx.name)}” (not on Wikidata, no exact name match). Commons only.</div>`;
      else if (tx.via === 'name') notes += `<div style="background:#fef6e7;padding:4px 6px;border-radius:2px;font-size:12px">Matched to iNaturalist by name (Wikidata has no iNaturalist ID for this article). Check the taxon before saving.</div>`;
      let editor;
      if (!slots) editor = '<div style="font-size:12px;color:#54595d;padding:6px 0">This infobox uses an image template (multiple image or crop); edit it in the wikitext.</div>';
      else editor = `<div style="display:flex;flex-direction:column;gap:6px">${slotTile('image')}${slotTile('image2')}</div>
        <label style="display:flex;gap:6px;align-items:center;font-size:12px;margin-top:6px"><input type="checkbox" data-wwd ${wdWikiPref.get() ? 'checked' : ''}> Also add to Wikidata (only if the item has no image)</label>
        <label style="display:flex;gap:6px;align-items:center;font-size:12px"><input type="checkbox" data-wthank ${thankPref.get() ? 'checked' : ''}> Thank iNaturalist observers (comment from your iNat account)</label>
        <button data-wsave ${dirty && !busy ? '' : 'disabled'} style="width:100%;margin-top:6px;padding:8px;border-radius:3px;border:1px solid #14866d;background:${dirty && !busy ? '#14866d' : '#c8ccd1'};color:#fff;font:bold 14px sans-serif;cursor:pointer">${busy ? 'Saving…' : 'Save images'}</button>
        ${dirty && !busy ? '<div style="text-align:right;margin-top:2px"><a href="#" data-wreset style="font-size:11px">Discard changes</a></div>' : ''}`;
      const tabBtn = (k, label) => `<button data-wtab="${k}" style="flex:1;padding:5px;border:1px solid #a2a9b1;border-bottom:${tab === k ? '2px solid #36c' : '1px solid #a2a9b1'};background:${tab === k ? '#fff' : '#f8f9fa'};cursor:pointer;font:bold 12px sans-serif">${label}</button>`;
      let source;
      if (tab === 'inat') {
        source = !tx?.inatId ? '' : `<label style="display:flex;gap:6px;align-items:center;font-size:12px;margin:4px 0"><input type="checkbox" data-wrg ${researchOnly ? 'checked' : ''}> Research grade only</label>
          ${candGrid(sortInat(inat.photos), inat.loading ? 'Loading…' : 'No photos with Wikimedia-compatible licenses.')}
          ${inat.error ? `<div style="color:#d33;font-size:12px">${esc(inat.error)}</div>` : ''}
          ${!inat.done && inat.photos.length ? `<button data-wmore style="width:100%;margin-top:5px;padding:4px;cursor:pointer" ${inat.loading ? 'disabled' : ''}>${inat.loading ? 'Loading…' : 'Load more'}</button>` : ''}`;
      } else {
        source = !tx ? '' : `<div style="font-size:11px;color:#54595d;margin:4px 0">Category: <a href="${esc('https://commons.wikimedia.org/wiki/Category:' + encodeURIComponent(tx.commonsCat.replace(/ /g, '_')))}" target="_blank">${esc(tx.commonsCat)}</a>${cm.used.size ? ' · files already in the article are hidden' : ''}${cm.hidden ? ` · ${cm.hidden} file${cm.hidden > 1 ? 's' : ''} of hybrids, cultivars, other species or distribution maps hidden` : ''}</div>
          ${candGrid(cm.files, cm.loading ? 'Loading…' : 'No files in this category.')}
          ${cm.error ? `<div style="color:#d33;font-size:12px">${esc(cm.error)}</div>` : ''}
          ${cm.subcats?.length && !cm.subLoaded ? `<button data-wsub style="width:100%;margin-top:5px;padding:4px;cursor:pointer" ${cm.loading ? 'disabled' : ''}>Show subcategories (${cm.subcats.length})</button>` : ''}`;
      }
      dlg.innerHTML = head + `<div style="padding:8px 10px">${notes}${editor}<div data-ws style="font-size:12px;margin:6px 0">${keepStatus}</div>
        <div style="display:flex;margin-top:4px">${tabBtn('inat', 'iNaturalist')}${tabBtn('commons', 'Commons')}</div>
        <div style="max-height:45vh;overflow:auto;padding-top:4px">${source}</div>
        <div style="font-size:11px;color:#54595d;margin-top:6px">Drag a photo onto a slot, edit the captions, then save.</div></div>`;
      wire();
    }
    const status = html => { const el = dlg.querySelector('[data-ws]'); if (el) el.innerHTML = html; };

    // ---- interaction ----
    function markDirty() {
      dirty = true;
      const b = dlg.querySelector('[data-wsave]');
      if (b && !busy) { b.disabled = false; b.style.background = '#14866d'; }
    }
    function wire() {
      dlg.querySelector('[data-wclose]').onclick = () => { if (!busy) { dlg.style.display = 'none'; pinned = false; } };
      dlg.querySelectorAll('[data-wtab]').forEach(b => { b.onclick = () => { tab = b.dataset.wtab; render(); }; });
      const rg = dlg.querySelector('[data-wrg]');
      if (rg) rg.onchange = () => { researchOnly = rg.checked; loadInat(true); };
      const more = dlg.querySelector('[data-wmore]');
      if (more) more.onclick = () => loadInat();
      const sub = dlg.querySelector('[data-wsub]');
      if (sub) sub.onclick = () => loadSubcats();
      const wwd = dlg.querySelector('[data-wwd]');
      if (wwd) wwd.onchange = () => wdWikiPref.set(wwd.checked);
      const wth = dlg.querySelector('[data-wthank]');
      if (wth) wth.onchange = () => thankPref.set(wth.checked);
      dlg.querySelectorAll('[data-wdrag]').forEach(img => {
        img.ondragstart = e => { e.dataTransfer.setData('text/x-wiki-cand', img.dataset.wdrag); e.dataTransfer.effectAllowed = 'copy'; };
      });
      if (!slots) return;
      dlg.querySelectorAll('[data-wcap]').forEach(inp => { inp.oninput = () => { slots[inp.dataset.wcap].caption = inp.value; markDirty(); }; });
      dlg.querySelectorAll('[data-wswap]').forEach(b => { b.onclick = () => { [slots.image, slots.image2] = [slots.image2, slots.image]; dirty = true; render(); }; });
      dlg.querySelectorAll('[data-wrm]').forEach(b => { b.onclick = () => { slots[b.dataset.wrm] = null; dirty = true; render(); }; });
      const reset = dlg.querySelector('[data-wreset]');
      if (reset) reset.onclick = e => { e.preventDefault(); slots = freshSlots(); dirty = false; render(); };
      const save = dlg.querySelector('[data-wsave]');
      if (save) save.onclick = () => saveSlots();
      dlg.querySelectorAll('[data-wslot]').forEach(el => {
        el.addEventListener('dragover', e => { e.preventDefault(); el.style.outline = '3px solid #36c'; });
        el.addEventListener('dragleave', () => { el.style.outline = ''; });
        el.addEventListener('drop', e => {
          e.preventDefault(); el.style.outline = '';
          const bodyFile = e.dataTransfer.getData('text/x-wiki-body');
          if (bodyFile) return placeBody(el.dataset.wslot, bodyFile);
          const c = cands[+e.dataTransfer.getData('text/x-wiki-cand')];
          if (c) placeCandidate(el.dataset.wslot, c);
        });
      });
    }
    // An image from the article body: it leaves the body when the infobox is saved, and keeps its body caption.
    function placeBody(k, file) {
      if (!slots) return status('<span style="color:#d33">This infobox uses an image template; move the image in the wikitext.</span>');
      if (['image', 'image2'].some(x => slots[x] && normFile(slots[x].file || '') === normFile(file))) return status('That image is already in the infobox.');
      const hit = findBodyFile(art.text, [file]);
      if (!hit) return status(`<span style="color:#d33">“${esc(file)}” isn’t written as [[File:…]] or in a &lt;gallery&gt; in this article’s wikitext (it may come from a template), so it can’t be moved.</span>`);
      if (!k) k = !slots.image ? 'image' : !slots.image2 ? 'image2' : null;
      if (!k) return status('<span style="color:#d33">Both infobox slots are in use: drop the image onto the slot it should replace.</span>');
      slots[k] = { file: hit.file, caption: hit.caption, orig: null, replaced: true, fromBody: hit.file };
      dirty = true;
      render();
    }
    // Body thumbnails and gallery images can be dragged onto the infobox or onto a slot in the dialog.
    edgeScroll();
    document.addEventListener('dragstart', e => {
      const b = bodyImage(e.target, box, dlg);
      if (!b) return;
      e.dataTransfer.setData('text/x-wiki-body', b.file);
      e.dataTransfer.effectAllowed = 'move';
      showBeside(b.img);
    }, true);
    box.addEventListener('dragover', e => { if (e.dataTransfer.types.includes('text/x-wiki-body')) { e.preventDefault(); box.style.outline = '3px solid #36c'; } });
    box.addEventListener('dragleave', () => { box.style.outline = ''; });
    box.addEventListener('drop', e => {
      const file = e.dataTransfer.getData('text/x-wiki-body');
      box.style.outline = '';
      if (!file) return;
      e.preventDefault();
      show();
      placeBody(null, file);
    });

    async function placeCandidate(k, c) {
      const it = { cand: c, caption: '', file: c.type === 'commons' ? c.file : null, orig: null, replaced: true };
      slots[k] = it;
      dirty = true;
      // Captions without a place stay blank unless they add something: the Commons file's own caption,
      // "Unidentified …" for a genus or higher, or a subspecies/variety name.
      if (c.type === 'commons') it.caption = c.caption || '';
      else {
        const t = c.taxon || tx.taxon;
        const name = ((t.rank_level ?? 0) >= 20 ? 'Unidentified ' : '') + taxonWiki(t);
        const keep = (t.rank_level ?? 10) >= 20 || (t.rank_level ?? 10) < 10;
        it.caption = keep ? name : '';
        const initial = it.caption;
        if (c.obs) placeText(c.obs).then(pl => { if (slots[k] === it && pl && it.caption === initial) { it.caption = name + ' in ' + pl; render(); } });
      }
      render();
    }

    // ---- save ----
    async function saveSlots() {
      if (!dirty || busy || !slots) return;
      const snap = { image: slots.image && { ...slots.image }, image2: slots.image2 && { ...slots.image2 } };
      const wantWikidata = wdWikiPref.get(), wantThanks = thankPref.get();
      busy = true; render('Saving…');
      const fresh = ['image', 'image2'].map(k => snap[k]).filter(x => x?.cand);
      const toast = jobToast(`${art.title} · infobox images`, fresh[0] ? candThumb(fresh[0].cand) : thumb(snap.image?.file || '', 80));
      const st = t => { toast.set(esc(t)); status(esc(t)); };
      const entry = { obsId: '', taxon: tx?.taxon?.name || tx?.name || art.title, kind: 'wiki-dialog', uploaded: false };
      let msg = '', firstUpload = null;
      const thanked = new Set();
      try {
        for (const [n, it] of fresh.entries()) {
          const c = it.cand, pre = `Image ${n + 1} of ${fresh.length}: `;
          if (c.type === 'commons') { it.file = c.file; firstUpload ||= { file: c.file, video: /\.(webm|ogv)$/i.test(c.file) }; continue; }
          let obs = c.obs;
          if (!obs && c.taxonPhoto) { st(pre + 'finding the observation for this selected photo…'); obs = await observationForPhoto(tx.inatId, c.photo.id); }
          // Without its observation, upload with what the photo record has (author name, photo link, license).
          const o = obs || { id: null, user: { name: c.photo.attribution_name || 'iNaturalist user', id: null }, taxon: c.taxon || tx.taxon, observed_on: '', place_guess: '', geojson: null, obscured: true };
          let convert = false, commonsOnly = false;
          if (isGif(c.photo)) {
            st(pre + 'checking GIF length…');
            const g = await gifInfo(c.photo);
            const long = !g || g.ms > CONFIG.maxGifSeconds * 1000;
            if (long && g && canConvertGifs()) convert = true; else if (long) commonsOnly = true;
          }
          const desc = it.caption ? commonsDescription(it.caption.trim()) : undefined;
          const r = convert ? await uploadConvertedGif(o, c.photo, t => st(pre + t), desc, tx.commonsCat) : await uploadToCommons(o, c.photo, t => st(pre + t), desc, tx.commonsCat);
          msg += `${msg ? '<br>' : ''}${r.uploaded ? 'Uploaded' : r.upgraded ? 'Same picture already on Commons; higher-resolution version uploaded over it:' : r.sameAs ? 'Same picture already on Commons (as large or larger), used:' : 'Already on Commons:'} <a href="${esc(commonsUrl(r.file))}" target="_blank">${esc(r.file)}</a>${obs ? '' : ' (observation not found; uploaded from the photo record)'}`;
          if (r.uploaded && CONFIG.structuredData) {
            try { await addStructuredData(r.file, o, c.photo, tx.qid ? { qid: tx.qid } : null, it.caption); if (r.gifUploaded) await addStructuredData(r.gifFile, o, c.photo, tx.qid ? { qid: tx.qid } : null, it.caption); }
            catch (e) { msg += `<br><span style="color:#d33">Structured data not added: ${esc(e.message || e)}</span>`; }
          }
          if (commonsOnly) { msg += `<br><span style="color:#d33">GIF over ${CONFIG.maxGifSeconds} s that couldn’t be converted: left out of the infobox (MOS:ANIMATION).</span>`; it.skip = true; continue; }
          it.file = r.file;
          if (r.uploaded) entry.uploaded = true;
          firstUpload ||= r;
          if (obs) it.obs = obs;
        }
        const out = {};
        for (const k of ['image', 'image2']) {
          const it = snap[k];
          out[k] = !it ? null : it.skip ? undefined : { file: it.file, raw: it.cand ? null : it.raw, orig: it.cand ? null : it.orig, replaced: !!it.cand || it.replaced, caption: (it.caption || '').trim(), fromBody: it.fromBody };
          if (it?.fromBody && !firstUpload && k === 'image') firstUpload = { file: it.file, video: /\.(webm|ogv)$/i.test(it.file) };
        }
        const moved = ['image', 'image2'].map(k => out[k]).filter(x => x?.fromBody);
        const usedFiles = ['image', 'image2'].map(k => out[k]).filter(Boolean).map(x => x.file);
        entry.file = usedFiles.join(', ');
        st('Updating Wikipedia…');
        msg += await withLock(art.title, async () => {
          art = await loadArticle(art.title);
          const before = getInfoboxImage(art.text);
          entry.firstImage = !before || (before.kind === 'none' && !before.image2);
          let base = art.text;
          for (const x of moved) {
            const hit = findBodyFile(base, [x.fromBody]);
            if (hit) base = removeBodyFile(base, hit);
          }
          const newText = writeSlots(base, out);
          entry.article = art.title;
          if (newText === art.text) return '<br>Article already up to date.';
          const sources = fresh.map(x => x.obs ? `iNaturalist observation ${x.obs.id}` : x.cand.type === 'commons' ? null : 'iNaturalist').filter(Boolean);
          const summary = `Infobox image${usedFiles.length > 1 ? 's' : ''}: ${usedFiles.map(f => `[[:File:${f}]]`).join(', ')}`.slice(0, 400) + (sources.length ? ` (${[...new Set(sources)].join(', ')})` : '')
            + (moved.length ? `; moved ${moved.map(x => `[[:File:${x.file}]]`).join(', ')} from the article body` : '');
          const edit = await saveArticle(art, newText, summary);
          entry.revid = edit.newrevid;
          entry.action = usedFiles.length > 1 ? 'infobox images (image + image2)' : 'infobox image';
          return `<br>Saved the infobox — <a href="https://en.wikipedia.org/w/index.php?diff=${edit.newrevid}" target="_blank">diff</a>`;
        });
        if (entry.revid && entry.firstImage && CONFIG.clearTalkFlags) {
          try { const t = await clearTalkPhotoFlags(entry.article, entry.revid); if (t) { entry.talkRevid = t.revid; msg += `<br>Removed ${esc(t.removed.join(', '))} from the talk page.`; } }
          catch (e) { msg += `<br><span style="color:#d33">Talk page not updated: ${esc(e.message || e)}</span>`; }
        }
        if (wantWikidata && firstUpload && entry.revid) {
          try { const w = await addToWikidata(tx.inatId, firstUpload.file, '', tx.qid, firstUpload.video ? 'P10' : 'P18'); msg += '<br>' + w.html; entry.wdQ = w.qid; entry.wdClaim = w.claim; }
          catch (e) { msg += `<br><span style="color:#d33">Wikidata: ${esc(e.message || e)}</span>`; }
        }
        if (entry.revid && wantThanks) {
          for (const it of fresh) {
            const id = it.obs?.id;
            if (!id || thanked.has(id) || activity.all().some(e => String(e.obsId) === String(id) && e.thanked)) continue;
            try { await thankObserver(id, entry.article); thanked.add(id); } catch (e) { msg += `<br><span style="color:#d33">Thank-you comment not posted on ${id}: ${esc(e.message || e)}</span>`; }
          }
          if (thanked.size) { entry.thanked = true; msg += `<br>Thanked ${thanked.size} observer${thanked.size > 1 ? 's' : ''} on iNaturalist.`; }
        }
        entry.obsId = fresh.find(x => x.obs)?.obs.id || '';
        activity.add(entry);
        if (entry.revid) usedObservers.credit(fresh.filter(x => x.obs).map(x => x.obs.user));
        toast.done(msg + (entry.revid ? '<br>Reloading the article…' : ''), true);
        status(`<span style="color:#14866d">${msg}</span>`);
        if (entry.revid) setTimeout(() => location.reload(), 2500);
        else { busy = false; dirty = false; render(); }
      } catch (e) {
        log(e);
        busy = false;
        const m = `<span style="color:#d33">Error: ${esc(e.message || e)}</span>${msg ? '<br>' + msg : ''}`;
        toast.done(m, false);
        render(m);
      }
    }
  }

  // ---------- Wikipedia: helpers for dragging body images ----------
  // Puts a dialog in the viewport beside a body image, on the side with more room (images may sit left, right or centre).
  function placeBeside(dlg, img, wMin, wMax) {
    dlg._beside = [img, wMin, wMax];
    if (!dlg._besideRO) {                          // keep it inside the viewport as its contents grow or shrink
      dlg._besideRO = new ResizeObserver(() => { if (dlg.style.position === 'fixed' && dlg._beside) placeBeside(dlg, ...dlg._beside); });
      dlg._besideRO.observe(dlg);
    }
    const r = img.getBoundingClientRect();
    const rightRoom = innerWidth - r.right - 18, leftRoom = r.left - 18, room = Math.max(rightRoom, leftRoom);
    const w = Math.max(wMin, Math.min(wMax, room, innerWidth - 16));
    Object.assign(dlg.style, { position: 'fixed', width: w + 'px', maxHeight: (innerHeight - 16) + 'px', overflowY: 'auto' });
    const h = Math.min(dlg.offsetHeight, innerHeight - 16);
    let left, top;
    if (room >= wMin) {
      left = rightRoom >= leftRoom ? r.right + 10 : r.left - w - 10;
      top = Math.min(Math.max(8, r.top), innerHeight - h - 8);
    } else {                                     // no room at the sides: below the image, else above it
      left = Math.min(Math.max(8, r.left), innerWidth - w - 8);
      top = r.bottom + 8 + h <= innerHeight ? r.bottom + 8 : Math.max(8, r.top - h - 8);
    }
    dlg.style.left = left + 'px';
    dlg.style.top = top + 'px';
  }
  // Back to the page-anchored position used beside the infobox.
  const unfix = dlg => { dlg._beside = null; Object.assign(dlg.style, { position: 'absolute', maxHeight: '', overflowY: '' }); };
  // The body image under a drag start: { img, file }, or null.
  function bodyImage(el, ...exclude) {
    const img = el?.closest?.('img') || (el?.matches?.('a') ? el.querySelector('img') : null);
    if (!img || exclude.some(x => x.contains(img)) || img.closest('[data-inat-infobox-panel]')) return null;
    if (!img.closest('#mw-content-text figure, #mw-content-text .thumb, #mw-content-text .gallerybox, #mw-content-text .gallery')) return null;
    const file = fileOfImg(img);
    return file ? { img, file } : null;
  }
  // While a body image is dragged, the page scrolls when the pointer nears the top or bottom edge.
  let edgeScrollOn = false;
  function edgeScroll() {
    if (edgeScrollOn) return;
    edgeScrollOn = true;
    let dy = 0, raf = 0;
    const tick = () => { if (dy) { scrollBy(0, dy); raf = requestAnimationFrame(tick); } else raf = 0; };
    document.addEventListener('dragover', e => {
      if (!e.dataTransfer.types.includes('text/x-wiki-body')) return;
      const edge = 70, y = e.clientY;
      dy = y < edge ? -Math.ceil((edge - y) / 3) : y > innerHeight - edge ? Math.ceil((y - innerHeight + edge) / 3) : 0;
      if (dy && !raf) raf = requestAnimationFrame(tick);
    });
    const stop = () => { dy = 0; };
    document.addEventListener('dragend', stop);
    document.addEventListener('drop', stop);
    document.addEventListener('dragleave', e => { if (!e.relatedTarget) stop(); });   // pointer left the window
    document.addEventListener('mousemove', stop);
  }

  // ---------- Wikipedia: drag body images into any infobox ({{Infobox …}}) ----------
  // Articles without a taxobox: dragging a body thumbnail or gallery image opens a small panel beside the infobox with
  // its image slots (main image, and image2 when the template has one); saving moves the image out of the body.
  async function wikiAnyInfoboxDrag(art, box) {
    let tdParams = null;
    const ib0 = findAnyInfobox(art.text);
    try {
      const r = await en.get({ action: 'templatedata', titles: 'Template:' + ib0.template, redirects: 1, includeMissingTitles: 1 });
      const pg = Object.values(r.pages || {})[0];
      if (pg?.params) tdParams = Object.keys(pg.params);
    } catch (e) { log('TemplateData lookup failed', e); }
    const layout = anyLayout(art.text, tdParams);
    if (!layout) return;
    log('infobox found on', art.title, layout);
    const fresh = () => { const r = readSlots(art.text, layout); return { image: r.image && { ...r.image }, image2: r.image2 && { ...r.image2 } }; };
    let slots = fresh(), dirty = false, busy = false;

    const dlg = document.createElement('div');
    dlg.dataset.inatInfoboxPanel = '1';
    dlg.style.cssText = 'position:absolute;z-index:100;display:none;background:#fff;color:#202122;border:1px solid #a2a9b1;border-radius:4px;'
      + 'box-shadow:0 2px 12px rgba(0,0,0,.25);font:13px/1.4 sans-serif;box-sizing:border-box';
    document.body.append(dlg);
    const place = () => {
      unfix(dlg);
      const r = box.getBoundingClientRect(), room = r.left - 16;
      const w = room >= 280 ? Math.min(380, room) : Math.max(280, Math.min(380, r.width));
      Object.assign(dlg.style, room >= 280
        ? { width: w + 'px', left: (scrollX + r.left - w - 10) + 'px', top: (scrollY + r.top) + 'px' }
        : { width: w + 'px', left: (scrollX + Math.max(8, r.right - w)) + 'px', top: (scrollY + r.bottom + 8) + 'px' });
    };
    const show = () => { if (dlg.style.display !== 'none') return; place(); dlg.style.display = 'block'; render(); };
    const showBeside = img => { dlg.style.display = 'block'; render(); placeBeside(dlg, img, 280, 380); };
    const status = html => { const el = dlg.querySelector('[data-as]'); if (el) el.innerHTML = html; };
    const inputCss = 'width:100%;box-sizing:border-box;padding:3px;border:1px solid #a2a9b1;border-radius:2px;font:11px monospace';
    const sm = 'padding:0 6px;border:1px solid #a2a9b1;border-radius:2px;background:#fff;cursor:pointer;font:11px sans-serif';
    const paramLabel = k => layout.slots[k][0];

    function tile(k) {
      const it = slots[k], label = k === 'image' ? `Main image (${paramLabel(k)})` : `Second image (${paramLabel(k)})`;
      if (it?.template) return `<div style="padding:10px 8px;border:2px solid #c8ccd1;border-radius:3px;color:#54595d;font-size:12px">${label}: an image template, left as it is.</div>`;
      if (!it) return `<div data-aslot="${k}" style="padding:14px 8px;border:2px dashed #a2a9b1;border-radius:3px;text-align:center;color:#54595d;font-size:12px">${label} (empty): drop an image here</div>`;
      return `<div data-aslot="${k}" style="background:#fff;border:2px solid ${it.fromBody ? '#36c' : '#c8ccd1'};border-radius:3px;padding:3px">
        <div style="font-size:10px;color:#54595d;margin-bottom:2px">${label}${it.fromBody ? ' · <b style="color:#36c">moved from the article body</b>' : ''}</div>
        <img src="${esc(thumb(it.file, 240))}" style="max-width:100%;max-height:150px;display:block;margin:auto">
        <div style="font-size:10px;color:#54595d;word-break:break-all">${esc(it.file)}</div>
        <input data-acap="${k}" value="${esc(it.caption || '')}" placeholder="Caption (${esc(layout.slots[k][1][0])})" style="${inputCss};margin-top:2px">
        <div style="display:flex;gap:3px;justify-content:flex-end;margin-top:2px">
          ${layout.slots.image2 && !slots.image?.template && !slots.image2?.template ? `<button data-aswap title="Swap the two images" style="${sm}">⇅</button>` : ''}<button data-arm="${k}" title="Remove this image" style="${sm}">×</button>
        </div></div>`;
    }
    function render(statusHtml) {
      if (dlg.style.display === 'none' && !statusHtml) return;
      const keep = statusHtml ?? dlg.querySelector('[data-as]')?.innerHTML ?? '';
      dlg.innerHTML = `<div style="display:flex;align-items:center;padding:6px 10px;background:#eaecf0;font-weight:bold;border-radius:4px 4px 0 0">
          <span style="flex:1">Infobox images · <span style="font-weight:normal">{{${esc(layout.template)}}}</span></span>
          <span data-aclose style="cursor:pointer;padding:0 4px" title="Close">×</span></div>
        <div style="padding:8px 10px;display:flex;flex-direction:column;gap:6px">
          ${tile('image')}
          ${layout.slots.image2 ? tile('image2') : `<div style="font-size:11px;color:#54595d">This infobox has no second image slot${layout.documented ? '' : ' that the script knows of (the template has no TemplateData)'}.</div>`}
          <button data-asave ${dirty && !busy ? '' : 'disabled'} style="width:100%;padding:8px;border-radius:3px;border:1px solid #14866d;background:${dirty && !busy ? '#14866d' : '#c8ccd1'};color:#fff;font:bold 14px sans-serif;cursor:pointer">${busy ? 'Saving…' : 'Save images'}</button>
          ${dirty && !busy ? '<div style="text-align:right"><a href="#" data-areset style="font-size:11px">Discard changes</a></div>' : ''}
          <div data-as style="font-size:12px">${keep}</div>
          <div style="font-size:11px;color:#54595d">Drag an image from the article onto the infobox or a slot. It leaves the article body when you save, and keeps its caption.</div>
        </div>`;
      dlg.querySelector('[data-aclose]').onclick = () => { if (!busy) dlg.style.display = 'none'; };
      dlg.querySelectorAll('[data-acap]').forEach(inp => { inp.oninput = () => { slots[inp.dataset.acap].caption = inp.value; markDirty(); }; });
      dlg.querySelectorAll('[data-aswap]').forEach(b => { b.onclick = () => { [slots.image, slots.image2] = [slots.image2, slots.image]; dirty = true; render(); }; });
      dlg.querySelectorAll('[data-arm]').forEach(b => { b.onclick = () => { slots[b.dataset.arm] = null; dirty = true; render(); }; });
      const reset = dlg.querySelector('[data-areset]');
      if (reset) reset.onclick = e => { e.preventDefault(); slots = fresh(); dirty = false; render(); };
      dlg.querySelector('[data-asave]').onclick = save;
      dlg.querySelectorAll('[data-aslot]').forEach(el => {
        el.addEventListener('dragover', e => { if (e.dataTransfer.types.includes('text/x-wiki-body')) { e.preventDefault(); el.style.outline = '3px solid #36c'; } });
        el.addEventListener('dragleave', () => { el.style.outline = ''; });
        el.addEventListener('drop', e => { e.preventDefault(); el.style.outline = ''; placeBody(el.dataset.aslot, e.dataTransfer.getData('text/x-wiki-body')); });
      });
    }
    function markDirty() {
      dirty = true;
      const b = dlg.querySelector('[data-asave]');
      if (b && !busy) { b.disabled = false; b.style.background = '#14866d'; }
    }
    function placeBody(k, file) {
      if (!file) return;
      if (['image', 'image2'].some(x => slots[x]?.file && normFile(slots[x].file) === normFile(file))) return status('That image is already in the infobox.');
      const hit = findBodyFile(art.text, [file]);
      if (!hit) return status(`<span style="color:#d33">“${esc(file)}” isn’t written as [[File:…]] or in a &lt;gallery&gt; in this article’s wikitext (it may come from a template), so it can’t be moved.</span>`);
      if (!k) k = !slots.image ? 'image' : layout.slots.image2 && !slots.image2 ? 'image2' : null;
      if (!k) return status(`<span style="color:#d33">${layout.slots.image2 ? 'Both infobox slots are in use: drop the image onto the slot it should replace.' : 'The infobox already has an image: drop onto it in this panel to replace it.'}</span>`);
      if (slots[k]?.template) return status('<span style="color:#d33">That slot holds an image template; edit it in the wikitext.</span>');
      slots[k] = { file: hit.file, caption: hit.caption, orig: null, replaced: true, fromBody: hit.file };
      dirty = true;
      render('');
    }

    edgeScroll();
    document.addEventListener('dragstart', e => {
      const b = bodyImage(e.target, box, dlg);
      if (!b) return;
      e.dataTransfer.setData('text/x-wiki-body', b.file);
      e.dataTransfer.effectAllowed = 'move';
      showBeside(b.img);
    }, true);
    box.addEventListener('dragover', e => { if (e.dataTransfer.types.includes('text/x-wiki-body')) { e.preventDefault(); box.style.outline = '3px solid #36c'; } });
    box.addEventListener('dragleave', () => { box.style.outline = ''; });
    box.addEventListener('drop', e => {
      const file = e.dataTransfer.getData('text/x-wiki-body');
      box.style.outline = '';
      if (!file) return;
      e.preventDefault();
      show();
      placeBody(null, file);
    });
    addEventListener('resize', () => { if (dlg.style.display !== 'none' && dlg.style.position !== 'fixed') place(); });

    async function save() {
      if (!dirty || busy) return;
      if (!(await killerConfirm(['image', 'image2'].map(k => slots[k]?.cand?.obs?.user).filter(Boolean)))) return;
      if (!(await dupeConfirm(['image', 'image2'].map(k => slots[k]?.cand).filter(c => c?.obs).map(c => ({ taxonName: c.obs.taxon?.name, user: c.obs.user, obs: c.obs, photo: c.photo }))))) return;
      if (!dirty || busy) return;
      const snap = { image: slots.image && { ...slots.image }, image2: slots.image2 && { ...slots.image2 } };
      busy = true; render('Saving…');
      const toast = jobToast(`${art.title} · infobox images`, thumb((snap.image || snap.image2)?.file || '', 80));
      const entry = { obsId: '', taxon: art.title, kind: 'wiki-infobox', uploaded: false };
      try {
        const out = {}, moved = [];
        for (const k of ['image', 'image2']) {
          const it = snap[k];
          out[k] = it?.template ? undefined : !it ? null : { file: it.file, raw: it.fromBody ? null : it.raw, orig: it.fromBody ? null : it.orig, replaced: !!it.fromBody || it.replaced, caption: (it.caption || '').trim() };
          if (it?.fromBody) moved.push(it);
        }
        const used = ['image', 'image2'].map(k => out[k]).filter(Boolean).map(x => x.file);
        entry.file = used.join(', ');
        const msg = await withLock(art.title, async () => {
          art = await loadArticle(art.title);
          const before = readSlots(art.text, layout);
          entry.firstImage = !before.image && !before.image2;
          let base = art.text;
          for (const x of moved) { const hit = findBodyFile(base, [x.fromBody]); if (hit) base = removeBodyFile(base, hit); }
          const newText = writeSlots(base, out, layout);
          entry.article = art.title;
          if (newText === art.text) return 'Article already up to date.';
          const summary = `Infobox image${used.length > 1 ? 's' : ''}: ${used.map(f => `[[:File:${f}]]`).join(', ')}`
            + (moved.length ? `; moved ${moved.map(x => `[[:File:${x.file}]]`).join(', ')} from the article body` : '');
          const edit = await saveArticle(art, newText, summary.slice(0, 480));
          entry.revid = edit.newrevid;
          entry.action = moved.length ? 'moved from the article body to the infobox' : 'infobox images';
          return `Saved the infobox — <a href="https://en.wikipedia.org/w/index.php?diff=${edit.newrevid}" target="_blank">diff</a>`;
        });
        let extra = '';
        if (entry.revid && entry.firstImage && CONFIG.clearTalkFlags) {
          try { const t = await clearTalkPhotoFlags(entry.article, entry.revid); if (t) { entry.talkRevid = t.revid; extra = `<br>Removed ${esc(t.removed.join(', '))} from the talk page.`; } }
          catch (e) { extra = `<br><span style="color:#d33">Talk page not updated: ${esc(e.message || e)}</span>`; }
        }
        activity.add(entry);
        toast.done(msg + extra + (entry.revid ? '<br>Reloading the article…' : ''), true);
        status(`<span style="color:#14866d">${msg}${extra}</span>`);
        if (entry.revid) setTimeout(() => location.reload(), 2500);
        else { busy = false; dirty = false; render(); }
      } catch (e) {
        log(e);
        busy = false;
        const m = `<span style="color:#d33">Error: ${esc(e.message || e)}</span>`;
        toast.done(m, false);
        render(m);
      }
    }
  }

  // ---------- Wikipedia: photo queue (Special:BlankPage/iNat-queue) ----------
  // Pick categories from the tree under Category:Wikipedia requested images of biota; their articles are then checked
  // in batches as they're read (empty taxobox → iNaturalist taxon, as in the article dialog: Wikidata P3151, else the
  // name → research-grade observations with CC0 / CC-BY / CC-BY-SA photos), and cards appear as soon as the first batch
  // is in. Each card proposes a photo, a caption and the resulting infobox; Approve uploads and saves in the background.
  const QUEUE_PAGE = 'Special:BlankPage/iNat-queue';
  const QUEUE_URL = 'https://en.wikipedia.org/wiki/' + QUEUE_PAGE;
  const QUEUE_ROOT = 'Category:Wikipedia requested images of biota';
  const QREJ = 'inatInfobox.queueRejected', QDONE = 'inatInfobox.queueDone', QOPT = 'inatInfobox.queueOptions', QCACHE = 'inatInfobox.queueCache9';
  // Check results live in IndexedDB (no 5 MB limit, untouched by script updates) and are reused for 7 days.
  const QCACHE_DAYS = 7;
  // Raised when the eligibility rules change in a way that could add articles; results with photos from older rules are
  // rechecked (they are rechecked again when their card opens anyway), results that left an article out are kept.
  const QRULES = 1;
  const cacheFresh = c => !!c && Date.now() - c.t < 864e5 * ((c.n > 0 && (c.r || 0) < QRULES) ? 0 : QCACHE_DAYS);
  const qdbOpen = (() => { let p = null; return () => (p ||= new Promise((res, rej) => {
    const r = indexedDB.open('inatInfobox', 3);
    r.onupgradeneeded = () => { for (const n of ['queue', 'lists', 'cards']) if (!r.result.objectStoreNames.contains(n)) r.result.createObjectStore(n); };
    r.onsuccess = () => res(r.result);
    r.onerror = () => { p = null; rej(r.error); };
  })); })();
  const qdb = {
    // Was all(): a cursor over the whole store, built into one object. With the "all articles" source
    // that is one entry per taxon-infobox article on the wiki, resident for the session. Results are
    // now fetched for the batch being checked, in a single transaction.
    async getMany(keys) {
      const db = await qdbOpen();
      return new Promise((res, rej) => {
        const tx = db.transaction('queue'), st = tx.objectStore('queue'), out = new Map();
        for (const k of keys) { const rq = st.get(k); rq.onsuccess = () => { if (rq.result) out.set(k, rq.result); }; }
        tx.oncomplete = () => res(out);
        tx.onerror = () => rej(tx.error);
      });
    },
    async put(entries) {
      const db = await qdbOpen();
      return new Promise((res, rej) => {
        const tx = db.transaction('queue', 'readwrite'), st = tx.objectStore('queue');
        for (const [k, v] of entries) st.put(v, k);
        tx.oncomplete = () => res(); tx.onerror = () => rej(tx.error);
      });
    },
    async getCard(key) {
      const db = await qdbOpen();
      return new Promise((res, rej) => { const rq = db.transaction('cards').objectStore('cards').get(key); rq.onsuccess = () => res(rq.result || null); rq.onerror = () => rej(rq.error); });
    },
    async putCard(key, v) {
      const db = await qdbOpen();
      return new Promise((res, rej) => { const tx = db.transaction('cards', 'readwrite'); tx.objectStore('cards').put(v, key); tx.oncomplete = () => res(); tx.onerror = () => rej(tx.error); });
    },
    async getList(key) {
      const db = await qdbOpen();
      return new Promise((res, rej) => { const rq = db.transaction('lists').objectStore('lists').get(key); rq.onsuccess = () => res(rq.result || null); rq.onerror = () => rej(rq.error); });
    },
    async putList(key, v) {
      const db = await qdbOpen();
      return new Promise((res, rej) => { const tx = db.transaction('lists', 'readwrite'); tx.objectStore('lists').put(v, key); tx.oncomplete = () => res(); tx.onerror = () => rej(tx.error); });
    },
    async clear() {
      const db = await qdbOpen();
      return new Promise((res, rej) => { const tx = db.transaction('queue', 'readwrite'); tx.objectStore('queue').clear(); tx.oncomplete = () => res(); tx.onerror = () => rej(tx.error); });
    },
  };
  const isQueuePage = () => /^\/wiki\/Special:BlankPage\/iNat-queue\/?$/i.test(decodeURIComponent(location.pathname));
  const lsGet = (k, d) => { try { const v = localStorage.getItem(k); return v ? JSON.parse(v) : d; } catch (e) { return d; } };
  const lsSet = (k, v) => { try { localStorage.setItem(k, JSON.stringify(v)); return true; } catch (e) { log('storage write failed', k, e); return false; } };
  const sleep = ms => new Promise(r => setTimeout(r, ms));
  const LICENSE_PARAM = 'photo_license=cc0,cc-by,cc-by-sa';
  const catLabel = cat => cat.replace(/^Category:/, '').replace(/^Wikipedia requested (images|photographs) (of )?/i, '') || cat.replace(/^Category:/, '');
  // Every request category, whatever its topic or place: categories whose names start with these.
  const QTREE_PREFIXES = ['Wikipedia requested images', 'Wikipedia requested photographs'];
  const QTREE_KEY = 'inatInfobox.queueCacheTree', QTREE_HOURS = 24;   // "queueCache" prefix: dropped first if storage fills
  // Templates of the infoboxes the queue fills (INFOBOX_RE), for a cheap check before reading wikitext.
  const QUEUE_INFOBOXES = ['Speciesbox', 'Subspeciesbox', 'Infraspeciesbox', 'Hybridbox', 'Taxobox', 'Automatic taxobox', 'Virusbox', 'Ichnobox', 'Oobox'].map(t => 'Template:' + t);

  // Of up to 50 titles, those whose page uses one of the queue's infoboxes (redirects followed).
  async function withTaxobox(titles) {
    const back = new Map(), hit = new Set();
    let cont = {};
    while (cont) {
      const r = await en.get({ action: 'query', prop: 'templates', tltemplates: QUEUE_INFOBOXES.join('|'), tllimit: 'max', titles: titles.join('|'), redirects: 1, ...cont });
      for (const x of [...(r.query.normalized || []), ...(r.query.redirects || [])]) back.set(x.to, back.get(x.from) || x.from);
      for (const pg of r.query.pages || []) if (pg.templates?.length) hit.add(back.get(pg.title) || pg.title);
      cont = r.continue || null;
    }
    return hit;
  }

  // The biota request tree (QUEUE_ROOT and everything under it, each category under its first parent), plus the
  // other request categories as a flat list for the optional sweep. Kept for a day.
  async function requestCatTree(progress) {
    const saved = lsGet(QTREE_KEY, null);
    if (saved && saved.v === 2 && Date.now() - saved.t < QTREE_HOURS * 36e5) return saved;
    const info = { [QUEUE_ROOT]: { pages: 0, subcats: 0 } }, kids = {}, queue = [QUEUE_ROOT];
    while (queue.length) {
      const cat = queue.shift(), subs = [];
      let cont = {};
      while (cont) {
        const r = await en.get({ action: 'query', list: 'categorymembers', cmtitle: cat, cmtype: 'subcat', cmlimit: 'max', cmprop: 'title', ...cont });
        for (const m of r.query.categorymembers) if (!info[m.title]) { info[m.title] = { pages: 0, subcats: 0 }; subs.push(m.title); }
        cont = r.continue || null;
      }
      for (let k = 0; k < subs.length; k += 50) {
        const r = await en.get({ action: 'query', prop: 'categoryinfo', titles: subs.slice(k, k + 50).join('|') });
        for (const pg of r.query.pages || []) info[pg.title] = { pages: pg.categoryinfo?.pages || 0, subcats: pg.categoryinfo?.subcats || 0 };
      }
      kids[cat] = subs.sort((x, y) => x.localeCompare(y));
      queue.push(...subs);
      progress?.(`Reading the biota categories… ${fmtN(Object.keys(info).length)}`);
    }
    const others = [];
    for (const prefix of QTREE_PREFIXES) {
      let cont = {};
      while (cont) {
        const r = await en.get({ action: 'query', list: 'allcategories', acprefix: prefix, aclimit: 'max', acprop: 'size', ...cont });
        for (const c of r.query.allcategories || []) if (c.pages > 0 && !info['Category:' + c.category]) others.push('Category:' + c.category);
        cont = r.continue || null;
      }
    }
    const tree = { v: 2, t: Date.now(), roots: [QUEUE_ROOT], kids, info, others };
    lsSet(QTREE_KEY, tree);
    return tree;
  }
  const fmtN = n => Number(n).toLocaleString('en-US');

  // Every article using one of the queue's infoboxes that has no page image (no picture anywhere in it), from the
  // transclusion lists: 500 articles per request. Titles are handed to onTitles as each batch arrives, so cards can
  // start before the list is complete. Kept in IndexedDB (progress included: an interrupted listing resumes) and
  // rebuilt after a week. alive() false stops it.
  const ALL_LIST_KEY = 'noImage', ALL_LIST_DAYS = 7;
  // Titles with a page image are kept too (imgTitles), for the body-image source; onImgTitles gets those.
  async function allNoImageList({ progress, onTitles, onImgTitles, gate, alive = () => true } = {}) {
    const saved = await qdb.getList(ALL_LIST_KEY).catch(() => null);
    const fresh = saved && saved.v === 2 && Date.now() - saved.t < ALL_LIST_DAYS * 864e5;
    if (fresh && saved.done) { onTitles?.(saved.titles); onImgTitles?.(saved.imgTitles); return saved; }
    const st = fresh ? saved : { v: 2, t: Date.now(), titles: [], imgTitles: [], total: 0, done: false, ti: 0, cont: {} };
    if (st.titles.length) onTitles?.(st.titles);
    if (st.imgTitles.length) onImgTitles?.(st.imgTitles);
    const have = new Set(st.titles), haveImg = new Set(st.imgTitles);
    // Each save structured-clones the whole title list, so it is written at most every 30 s rather than
    // every ten API rounds.
    let lastSave = Date.now();
    const save = force => {
      if (!force && Date.now() - lastSave < 30000) return Promise.resolve();
      lastSave = Date.now();
      return qdb.putList(ALL_LIST_KEY, st).catch(e => log('article list not saved', e));
    };
    for (; st.ti < QUEUE_INFOBOXES.length; st.ti++, st.cont = {}) {
      const tpl = QUEUE_INFOBOXES[st.ti];
      let cont = st.cont;
      while (cont) {
        if (!alive()) { await save(true); return st; }
        await gate?.();                      // wait while the checker is behind, so the backlog stays small
        if (!alive()) { await save(true); return st; }
        const r = await en.get({ action: 'query', generator: 'embeddedin', geititle: tpl, geinamespace: 0, geilimit: 'max', prop: 'pageprops', ppprop: 'page_image_free|page_image', ...cont });
        const add = [], addImg = [];
        for (const pg of r.query?.pages || []) {
          st.total++;
          if (pg.pageprops?.page_image_free || pg.pageprops?.page_image) { if (!haveImg.has(pg.title)) { haveImg.add(pg.title); st.imgTitles.push(pg.title); addImg.push(pg.title); } continue; }
          if (have.has(pg.title)) continue;
          have.add(pg.title); st.titles.push(pg.title); add.push(pg.title);
        }
        cont = r.continue || null;
        st.cont = cont || {};
        if (add.length) onTitles?.(add);
        if (addImg.length) onImgTitles?.(addImg);
        progress?.(`listing taxon-infobox articles (${tpl.replace('Template:', '')}): ${fmtN(st.titles.length)} without an image so far`);
        await save();
      }
    }
    st.done = true;
    await save(true);
    return st;
  }

  // Wikitext and Wikidata item for up to 50 titles. Map: requested title → { title, text, qid } (missing pages absent).
  async function fetchPages(titles) {
    const out = new Map(), back = new Map(), byTitle = new Map();
    let cont = {};
    while (cont) {
      const r = await en.get({ action: 'query', prop: 'revisions|pageprops', rvprop: 'content', rvslots: 'main', ppprop: 'wikibase_item', titles: titles.join('|'), redirects: 1, ...cont });
      for (const x of [...(r.query.normalized || []), ...(r.query.redirects || [])]) back.set(x.to, back.get(x.from) || x.from);
      for (const p of r.query.pages || []) {
        if (p.missing || p.invalid) continue;
        const e = byTitle.get(p.title) || { title: p.title, text: null, qid: null };
        if (p.revisions?.[0]) e.text = p.revisions[0].slots.main.content;
        if (p.pageprops?.wikibase_item) e.qid = p.pageprops.wikibase_item;
        byTitle.set(p.title, e);
      }
      cont = r.continue || null;
    }
    for (const [t, e] of byTitle) if (e.text != null) out.set(back.get(t) || t, e);
    return out;
  }

  async function wikiQueue() {
    document.title = 'iNaturalist photo queue – Wikipedia';
    const h = document.getElementById('firstHeading');
    if (h) h.textContent = 'iNaturalist photo queue';
    const host = document.getElementById('mw-content-text') || document.body;
    const app = document.createElement('div');
    app.style.cssText = 'font:14px/1.45 sans-serif;color:#202122';
    host.replaceChildren(app);

    const rejected = new Set(lsGet(QREJ, []));
    const done = lsGet(QDONE, {});
    const cache = {};                   // write buffer only: results waiting to be saved to IndexedDB
    // Saved results live in IndexedDB and are read per batch (qdb.getMany). Any older results still in
    // localStorage are moved over once, then removed there.
    const cacheReady = (async () => {
      const old = {};
      try {
        for (const k of Object.keys(localStorage)) if (/^inatInfobox\.queueCache\d*$/.test(k)) { Object.assign(old, lsGet(k, {})); localStorage.removeItem(k); }
      } catch (e) {}
      const entries = Object.entries(old);
      if (entries.length) await qdb.put(entries).catch(e => log('migration of saved results failed', e));
    })();
    const skipped = new Set();          // this session only
    // excl: request categories you unticked (everything else is loaded); tree2: a selection was made in the full tree.
    const opts = { cats: [], excl: [], tree2: false, others: false, source: 'cats', groups: {}, minN: 1, sort: 'load', researchOnly: true, ...lsGet(QOPT, {}) };
    if (opts.treeV !== 2) { opts.excl = []; opts.tree2 = false; opts.treeV = 2; }   // the 12.4 tree of all request categories is gone
    const saveOpts = () => lsSet(QOPT, opts);
    // ?source=sent: opened from Wikipedia mode's "Send to the queue" button.
    const fromSend = new URLSearchParams(location.search).get('source') === 'sent' && !!sentList();
    if (fromSend) { opts.source = 'sent'; saveOpts(); }
    if (opts.source === 'sent' && !sentList()) { opts.source = 'cats'; saveOpts(); }
    const preps = new Map();            // title → Promise<prep>
    let items = [];                     // loaded articles with compatible photos, in load order
    let lstate = null;                  // loader progress
    let loadRun = 0, view = opts.tree2 || fromSend ? 'queue' : 'tree';
    const excl = new Set(opts.excl);
    let treeP = null, treeData = null, treeMsg = '';
    const getTree = () => (treeP ||= requestCatTree(m => { treeMsg = m; if (view === 'tree') showTreeProgress(); else renderSideSoon(); })
      .then(t => (treeData = t)).catch(e => { treeP = null; throw e; }));
    let allData = null;   // the article list once complete (or as far as it got)
    // Tree order with each category's group: its first-level subcategory under biota (animals, plants…).
    function treeOrder(t) {
      const out = [];
      const go = (c, depth, group) => { const g = depth <= 1 ? catLabel(c) : group; out.push({ cat: c, depth, group: g }); for (const k of t.kids[c] || []) go(k, depth + 1, g); };
      for (const r of t.roots) go(r, 0, catLabel(r));
      return out;
    }
    let card = null;                    // { item, prep, main, second, cap1, cap2, edited1, edited2 }
    const autoNotes = [];
    let killOpen = false;   // the sidebar's list of tagged observers, kept open across redraws
    let dbgOpen = false;    // the debug log, likewise
    let usedOpen = false;   // the most-used observers, likewise
    let blockOpen = false;  // the blocked observers, likewise

    const visible = () => {
      const list = items.filter(x => !rejected.has(x.title) && !done[x.title] && !skipped.has(x.title)
        && (x.kind === 'body' || x.commonsOnly || x.fo || x.n >= opts.minN) && opts.groups[x.group] !== false);
      if (opts.sort === 'n') list.sort((a, b) => b.n - a.n);
      else if (opts.sort === 'az') list.sort((a, b) => a.title.localeCompare(b.title));
      return list;
    };
    const fmt = n => Number(n).toLocaleString('en-US');
    const box = 'background:#fff;border:1px solid #c8ccd1;border-radius:4px';
    const btn = (attr, label, style = '') => `<button ${attr} style="padding:6px 14px;border:1px solid #a2a9b1;border-radius:3px;background:#f8f9fa;color:#202122;cursor:pointer;font:bold 14px sans-serif;${style}">${label}</button>`;

    // ----- loading: articles of the chosen categories, checked 50 at a time -----
    const dirty = new Set();
    // Why articles of the current load didn't become cards (shown in the sidebar once loading is done).
    const why = (key, c) => {
      if (!lstate || c?.n > 0 || c?.pend || c?.taxon?.featuredOk?.length) return;
      lstate.whyT ||= new Set(); if (lstate.whyT.has(key)) return; lstate.whyT.add(key);
      const d = String(c?.d || 'no compatible research-grade photos').replace(/ \(“.*$/, '').replace(/; featured photo to check$/, '');
      (lstate.why ||= {})[d] = (lstate.why[d] || 0) + 1;
    };
    const setCache = (key, v) => {
      why(key, v);
      cache[key] = { ...v, t: Date.now(), r: QRULES };
      dirty.add(key);
      if (dirty.size >= 50) flushCache();
    };
    function flushCache() {
      if (!dirty.size) return;
      const keys = [...dirty];
      const entries = keys.filter(k => cache[k]).map(k => [k, cache[k]]);
      dirty.clear();
      for (const k of keys) delete cache[k];   // pending writes only; reads come from IndexedDB
      qdb.put(entries).catch(e => log('queue results not saved', e));
    }
    function addItem(it) {
      items.push(it);
      lstate.found++;
      if (!it.kind) { preloadQ.push(it); preloadCards(); }   // cards without usable iNaturalist photos drop out here
      if (!card && view === 'queue') show(); else renderSideSoon();
    }
    const deferred = [];   // articles waiting for the second (name-search) pass
    // Files in Commons categories, 50 categories a request (Commons only): Map(category → file count).
    async function commonsCounts(cats) {
      const out = new Map(), list = [...new Set(cats.filter(Boolean))];
      for (let k = 0; k < list.length; k += 50) {
        const r = await commons.get({ action: 'query', prop: 'categoryinfo', titles: list.slice(k, k + 50).map(c => 'Category:' + c).join('|') }).catch(() => null);
        const back = new Map((r?.query?.normalized || []).map(x => [x.to, x.from]));
        for (const pg of r?.query?.pages || []) out.set((back.get(pg.title) || pg.title).replace(/^Category:/, ''), pg.categoryinfo?.files || 0);
      }
      return out;
    }
    // A card with no compatible iNaturalist photos but files in the taxon's Commons category (cm: their number).
    // Or no research-grade ones, but a featured photo for the taxon with a compatible license (fo: checked on the card).
    const commonsItem = (it, c) => { const fo = !!c.taxon?.featuredOk?.length;
      return { ...it, title: c.title || it.title, inat: c.inat, qid: c.qid, n: 0, cm: c.cm, fo, commonsOnly: !fo, taxon: c.taxon, via: c.via, commonsCat: c.commonsCat }; };
    async function checkChunk(chunk, run) {
      let fresh = [];
      const saved = await qdb.getMany(chunk.map(x => x.title)).catch(e => { log('saved results unavailable', e); return new Map(); });
      if (run !== loadRun) return;   // a newer load has started (another source or group)
      const foLater = [];   // saved results without research-grade photos, from before featured photos were noted
      for (const it of chunk) {
        const c = cache[it.title] || saved.get(it.title);
        if (cacheFresh(c) && c.pend) { deferred.push({ ...c.pend, key: it.title, group: it.group }); lstate.deferredN = deferred.length; continue; }
        if (cacheFresh(c)) {
          lstate.checked++;
          lstate.saved = (lstate.saved || 0) + 1;
          why(it.title, c);
          if (c.n > 0) addItem({ ...it, title: c.title || it.title, inat: c.inat, qid: c.qid, n: c.n, taxon: c.taxon, via: c.via, commonsCat: c.commonsCat });
          else if (c.taxon?.featuredOk?.length) addItem(commonsItem(it, c));
          else if (c.cm > 0 && c.inat && c.taxon && c.taxon.featuredOk === undefined) foLater.push({ it, c });
        } else fresh.push(it);
      }
      // Their taxa are read 30 a request (iNaturalist), and only those with a compatibly licensed featured photo
      // become cards.
      for (let k = 0; k < foLater.length; k += 30) {
        const part = foLater.slice(k, k + 30);
        lstate.step = 'checking featured photos of earlier results';
        const r = await inatGet(`https://api.inaturalist.org/v1/taxa/${[...new Set(part.map(x => x.c.inat))].join(',')}`, 'low').catch(e => { log('featured photos', e); return null; });
        if (!r || run !== loadRun) break;
        const byId = new Map((r.results || []).map(t => [String(t.id), t]));
        for (const { it, c } of part) {
          const t = byId.get(String(c.inat));
          if (!t) continue;
          Object.assign(c.taxon, { featured: slimTaxon(t).featured, featuredOk: slimTaxon(t).featuredOk, ancestor_ids: t.ancestor_ids || [] });
          setCache(it.title, c);
          if (c.taxon.featuredOk.length) addItem(commonsItem(it, c));
        }
      }
      if (!fresh.length) return;
      // Only articles with one of the queue's infoboxes are read in full (request categories by place hold many others).
      lstate.step = 'checking infoboxes';
      const need = fresh.filter(x => !x.boxed);
      const boxed = need.length ? await withTaxobox(need.map(x => x.title)) : new Set();
      for (const x of fresh) if (x.boxed) boxed.add(x.title);
      if (run !== loadRun) return;
      lstate.checked += fresh.length - boxed.size;
      lstate.noBox = (lstate.noBox || 0) + fresh.length - boxed.size;
      for (const x of fresh) if (!boxed.has(x.title)) setCache(x.title, { n: 0, d: 'no taxon infobox' });
      fresh = fresh.filter(x => boxed.has(x.title));
      if (!fresh.length) return;
      lstate.step = 'reading articles';
      const pages = await fetchPages(fresh.map(x => x.title));
      if (run !== loadRun) return;
      const cands = [];
      for (const it of fresh) {
        const p = pages.get(it.title);
        const info = p && getInfoboxImage(p.text);
        const part = p && aboutPartOfTaxon(p.text);
        if (p) it.artHybrid = articleIsHybrid({ title: p.title, text: p.text });
        const d = !p ? 'no article' : !info ? 'no taxobox' : (info.kind !== 'none' || info.image2) ? 'has an image' : part ? `about a population or form (“${part}”)` : null;
        if (d) { setCache(it.title, { n: 0, d }); lstate.checked++; continue; }
        const spec = infoboxTaxonSpec(p.text, p.title);
        cands.push({ key: it.title, group: it.group, title: p.title, qid: p.qid, name: spec.name, speciesLevel: spec.speciesLevel, inat: null, artHybrid: it.artHybrid, hint: it.inatHint, hintName: it.hintName });
      }
      // The article's iNaturalist taxon, as in the article dialog: Wikidata's iNaturalist taxon ID, else an exact name match.
      const qids = [...new Set(cands.map(c => c.qid).filter(Boolean))];
      if (qids.length) {
        lstate.step = 'reading Wikidata';
        try {
          const r = await wd.get({ action: 'wbgetentities', ids: qids.join('|'), props: 'claims' });
          for (const c of cands) {
            const cl = c.qid && r.entities?.[c.qid]?.claims;
            const vs = (cl?.P3151 || []).map(x => x.mainsnak?.datavalue?.value).filter(Boolean).map(String);
            if (vs.length) { c.inat = vs[0]; c.inatAll = vs; c.via = 'wikidata'; }
            const cat = cl?.P373?.[0]?.mainsnak?.datavalue?.value;
            if (cat) c.commonsCat = cat;
          }
        } catch (e) { log('Wikidata lookup failed', e); }
      }
      // From a taxon scan: the scanned iNaturalist taxon when the article's infobox names it exactly (no name search).
      for (const c of cands) if (!c.inat && c.hint && c.name && c.hintName && c.name.trim().toLowerCase() === c.hintName.toLowerCase()) { c.inat = c.hint; c.via = 'name'; }
      // Articles that need an iNaturalist name search (one request each) wait for the second pass; the rest (about one
      // request per 30 articles) go on now.
      const later = cands.filter(c => !c.inat && c.name);
      for (const c of later) {
        const pend = { title: c.title, qid: c.qid, name: c.name, speciesLevel: c.speciesLevel, artHybrid: c.artHybrid, commonsCat: c.commonsCat };
        setCache(c.key, { n: 0, d: 'waiting for a name match on iNaturalist', pend });
        deferred.push({ ...pend, key: c.key, group: c.group });
      }
      lstate.deferredN = deferred.length;
      await finishCands(cands.filter(c => !later.includes(c)), run);
    }
    // Body-image source: Wikipedia only (50 articles a request). Saved under "body|<title>".
    // File names that mark maps and diagrams (a bare "range" is left out: "Lamb Range" is a place).
    const BODY_MAP_RE = /\b(maps?|range[ _-]?maps?|distribution|locator|diagram|chart|cladogram|verbreitung|verbreitungskarte|carte|mapa|areal)\b|\.svg$/i;
    async function checkBodyChunk(chunk, run) {
      const fresh = [];
      const saved = await qdb.getMany(chunk.map(x => 'body|' + x.title)).catch(() => new Map());
      for (const it of chunk) {
        const c = cache['body|' + it.title] || saved.get('body|' + it.title);
        if (cacheFresh(c)) { lstate.checked++; lstate.saved = (lstate.saved || 0) + 1; if (c.n > 0) addItem({ title: c.title || it.title, kind: 'body', group: it.group, n: c.n, files: c.files }); }
        else fresh.push(it);
      }
      if (!fresh.length) return;
      lstate.step = 'reading articles';
      const pages = await fetchPages(fresh.map(x => x.title));
      if (run !== loadRun) return;
      for (const it of fresh) {
        const p = pages.get(it.title);
        const info = p && getInfoboxImage(p.text);
        const files = info && info.kind === 'none' && !info.image2 ? listBodyFiles(p.text) : [];
        const d = !p ? 'no article' : !info ? 'no taxobox' : (info.kind !== 'none' || info.image2) ? 'has an infobox image' : !files.length ? 'no body images' : null;
        const n = d ? 0 : files.length;
        setCache('body|' + it.title, { n, title: p?.title, files: n ? files : undefined, d });
        lstate.checked++;
        if (n) addItem({ title: p.title, kind: 'body', group: it.group, n, files });
      }
    }
    // Second pass: name searches for the articles left without Wikidata's iNaturalist ID, 20 at a time.
    async function namePass(run) {
      const total = deferred.length;
      while (deferred.length && run === loadRun) {
        while (run === loadRun && (loadPaused || overBudget() || (!overnight && view === 'queue' && visible().length >= 25))) { lstate.paused = true; renderSideSoon(); await sleep(loadPaused ? 500 : overBudget() ? 60000 : 1500); }
        lstate.paused = false;
        const chunk = deferred.splice(0, 20);
        for (const c of chunk) {
          if (run !== loadRun) return;
          lstate.step = `second pass: matching names on iNaturalist (${total - deferred.length - chunk.length + chunk.indexOf(c) + 1} of ${total})`;
          lstate.deferredN = deferred.length + chunk.length - chunk.indexOf(c);
          renderSideSoon();
          try {
            const r = await inatGet(`https://api.inaturalist.org/v1/taxa?q=${encodeURIComponent(c.name)}&per_page=10&is_active=true`, 'low');
            const hit = (r.results || []).find(t => t.name.toLowerCase() === c.name.toLowerCase() && rankFits(t, c.speciesLevel));
            if (hit) { c.inat = String(hit.id); c.via = 'name'; }
          } catch (e) { log('iNaturalist name lookup failed', c.name, e); }
        }
        try { await finishCands(chunk, run); }
        catch (e) { log('name pass batch failed', e); lstate.failed = (lstate.failed || 0) + chunk.length; lstate.lastError = e.message || String(e); }
        lstate.deferredN = deferred.length;
      }
    }
    // Ranks, merges, hybrids, title check and photo counts for articles whose iNaturalist taxon is known (or not found).
    async function finishCands(cands, run) {
      if (!cands.length || run !== loadRun) return;
      // Species and below only, by iNaturalist's own rank for the taxon (whatever Wikidata or the infobox says).
      const rankOf = {};
      const fetchTaxa = async list => {
        for (let k = 0; k < list.length; k += 30) {
          const r = await inatGet(`https://api.inaturalist.org/v1/taxa/${list.slice(k, k + 30).join(',')}?all_names=true`, 'low');
          for (const t of r.results || []) rankOf[String(t.id)] = t;
        }
      };
      lstate.step = 'reading iNaturalist ranks';
      await fetchTaxa([...new Set(cands.flatMap(c => c.inatAll || (c.inat ? [c.inat] : [])))]);
      // Wikidata may hold several IDs, or one iNaturalist has since replaced: use the active taxon. A replacement is
      // followed only when it keeps the name's last epithet — a change of rank or genus ("Leiolepis belliana ocellata"
      // → "Leiolepis ocellata"). A different epithet means iNaturalist merged the taxon into another species
      // ("Laminaria agardhii" → "Saccharina latissima") that Wikipedia keeps apart: no taxon for the article.
      for (const c of cands) {
        if (!c.inat) continue;
        const ids = c.inatAll || [c.inat];
        const active = ids.find(id => rankOf[id] && rankOf[id].is_active !== false);
        if (active) { c.inat = active; continue; }
        const old = ids.map(id => rankOf[id]).find(t => t?.current_synonymous_taxon_ids?.length === 1);
        if (old) { c.inat = String(old.current_synonymous_taxon_ids[0]); c.replaces = old.name; }
      }
      const missing = [...new Set(cands.map(c => c.inat).filter(id => id && !rankOf[id]))];
      if (missing.length) await fetchTaxa(missing);
      for (const c of cands) {
        if (!c.replaces || !c.inat) continue;
        const now = rankOf[c.inat];
        if (!now || !sameEpithet(c.replaces, now.name)) { c.merged = `${c.replaces} → ${now?.name || c.inat}`; c.inat = null; }
      }
      for (const c of cands) {
        const t = c.inat && rankOf[c.inat];
        if (t && isHybridTaxon(t) !== !!c.artHybrid) { c.merged = isHybridTaxon(t) ? `${t.name} is a hybrid; the article isn’t about it` : `the article is about a hybrid, ${t.name} isn’t one`; c.inat = null; }
      }
      for (const c of cands) {
        const t = c.inat && rankOf[c.inat];
        if (c.inat && !((t?.rank_level ?? 99) <= 10)) { c.above = t?.rank || 'unknown rank'; c.inat = null; }
        else if (c.inat && c.via === 'name' && t && !titleFits(t, c.title)) { c.above = null; c.titleMiss = t.name; c.inat = null; }
        else if (t) c.taxon = slimTaxon(t);
      }
      if (run !== loadRun) return;
      const ids = [...new Set(cands.map(c => c.inat).filter(Boolean))], n = {};
      if (ids.length) {
        lstate.step = 'counting compatible observations';
        const want = new Set(ids);
        for (let page = 1; page <= 5; page++) {
          const r = await inatGet(`https://api.inaturalist.org/v1/observations/species_counts?taxon_id=${ids.join(',')}&${LICENSE_PARAM}&quality_grade=research&per_page=500&page=${page}`, 'low');
          for (const x of r.results || []) for (const id of [x.taxon.id, ...(x.taxon.ancestor_ids || [])].map(String)) if (want.has(id)) n[id] = (n[id] || 0) + x.count;
          if (!r.results?.length || page * 500 >= r.total_results) break;
        }
      }
      if (run !== loadRun) return;
      // Taxa without compatible iNaturalist photos: how many files their Commons category has (Commons only).
      const noPhotos = [], cmN = new Map();   // Commons files no longer make a card on their own, so they aren't counted
      for (const c of cands) {
        c.n = c.inat ? n[c.inat] || 0 : 0;
        c.cm = noPhotos.includes(c) ? cmN.get(c.commonsCat) || 0 : undefined;
        setCache(c.key, { n: c.n, cm: c.cm, inat: c.inat, qid: c.qid, title: c.title, taxon: c.taxon, via: c.via, commonsCat: c.commonsCat, d: c.merged ? (c.merged.includes('hybrid') ? c.merged : `iNaturalist merged it into another species (${c.merged})`) : c.above ? `iNaturalist taxon is a ${c.above}` : c.titleMiss ? `title isn’t a name iNaturalist has for ${c.titleMiss}` : !c.inat ? 'no iNaturalist taxon' : !c.n ? (c.taxon?.featuredOk?.length ? 'no compatible research-grade photos; featured photo to check' : 'no compatible research-grade photos') : null });
        lstate.checked++;
        if (c.n > 0) addItem({ title: c.title, group: c.group, inat: c.inat, qid: c.qid, n: c.n, taxon: c.taxon, via: c.via, commonsCat: c.commonsCat });
        else if (c.taxon?.featuredOk?.length) addItem(commonsItem({ group: c.group }, c));
      }
    }
    // Pause button: the loader (listing and checking) waits; cards you open still load.
    let loadPaused = false;
    // Overnight: keeps checking past the 25 cards ready ahead (they wait for you in the queue), keeps the screen
    // awake while this tab is in front, and stops for the night once iNaturalist requests over the past 24 hours
    // reach the budget.
    // iNaturalist's developer page asks for 60 requests a minute or fewer (hard cap 100) and names no daily request
    // limit; its older API documentation also asked to stay under 10,000 a day, which is kept here as the budget.
    const OVERNIGHT_BUDGET = 10000;
    let overnight = false, wakeLock = null;
    const overBudget = () => overnight && inatRequests24h() >= OVERNIGHT_BUDGET;
    async function holdWake() {
      if (!overnight || wakeLock || document.visibilityState !== 'visible' || !navigator.wakeLock) return;
      try { wakeLock = await navigator.wakeLock.request('screen'); wakeLock.addEventListener('release', () => { wakeLock = null; }); } catch (e) { log('wake lock refused', e); }
    }
    document.addEventListener('visibilitychange', holdWake);
    function setOvernight(on) {
      overnight = on;
      if (on) holdWake(); else { wakeLock?.release().catch(() => {}); wakeLock = null; }
      renderSide();
      if (!card && view === 'queue') waiting();
    }
    async function load() {
      loadControlledTerms().catch(e => log('controlled terms', e));
      resolveGroupIds().catch(e => log('group ids', e));
      const run = ++loadRun;
      loadPaused = false;
      items = []; preps.clear(); card = null;
      lstate = { checked: 0, found: 0, seen: 0, cats: 0, done: false, error: null };
      deferred.length = 0;
      const seenCat = new Set(), seenT = new Set();
      let buf = [];
      // Until the first card is found, batches of 10 (quick first results); after that, 50.
      const flush = async all => {
        const size = () => (opts.source === 'body' ? 50 : lstate.found ? 50 : 10);
        while (run === loadRun && (buf.length >= size() || (all && buf.length))) {
          // Far enough ahead of you: wait, leaving iNaturalist's request budget to the cards.
          while (run === loadRun && (loadPaused || overBudget() || (!overnight && view === 'queue' && visible().length >= 25))) { lstate.paused = true; renderSideSoon(); await sleep(loadPaused ? 500 : overBudget() ? 60000 : 1500); }
          lstate.paused = false;
          const chunk = buf.splice(0, size());
          try { await (opts.source === 'body' ? checkBodyChunk : checkChunk)(chunk, run); }
          catch (e) { log('batch failed', e); lstate.failed = (lstate.failed || 0) + chunk.length; lstate.lastError = e.message || String(e); lstate.checked += 0; }
        }
        renderSideSoon();
      };
      // A ticked request category: its talk pages (and articles). Its subcategories that are request categories are
      // read on their own if ticked; other subcategories are read as part of it.
      let tree = null;
      const walk = async (cat, group, depth) => {
        if (seenCat.has(cat) || run !== loadRun) return;
        seenCat.add(cat);
        lstate.cats++;
        const subs = [];
        let cont = {};
        while (cont && run === loadRun) {
          while (loadPaused && run === loadRun) await sleep(500);
          const r = await en.get({ action: 'query', list: 'categorymembers', cmtitle: cat, cmtype: 'page|subcat', cmlimit: 'max', cmprop: 'title', ...cont });
          for (const m of r.query.categorymembers) {
            if (m.ns === 14) { subs.push(m.title); continue; }
            const t = m.ns === 1 ? m.title.replace(/^Talk:/, '') : m.ns === 0 ? m.title : null;
            if (t && !seenT.has(t)) { seenT.add(t); buf.push({ title: t, group }); lstate.seen++; }
          }
          cont = r.continue || null;
          lstate.reading = catLabel(cat);
          renderSideSoon();
          await flush(false);
        }
        for (const s of subs) if (!tree.known.has(s)) await walk(s, group, depth + 1);
      };
      show();
      try {
        lstate.step = 'reading saved results';
        await cacheReady;
        lstate.step = 'listing request categories';
        if (opts.source === 'body') {
          // Taxon-infobox articles that show a picture somewhere: those whose infobox is empty but whose body has images.
          lstate.step = 'listing taxon-infobox articles';
          let listDone = false, listErr = null;
          allNoImageList({
            alive: () => run === loadRun,
            gate: async () => { while (run === loadRun && (loadPaused || buf.length > 2000)) await sleep(500); },
            progress: m => { lstate.listing = m; renderSideSoon(); },
            onImgTitles: ts => { for (const t of ts) buf.push({ title: t, group: 'body images', boxed: true }); lstate.seen += ts.length; },
          }).then(l => { if (run === loadRun) { allData = l; lstate.listing = null; } }).catch(e => { listErr = e; }).finally(() => { listDone = true; });
          let lastAdd = Date.now(), lastLen = 0;
          while (run === loadRun && (!listDone || buf.length)) {
            if (buf.length !== lastLen) { lastLen = buf.length; lastAdd = Date.now(); }
            const idle = buf.length && Date.now() - lastAdd > 3000;
            if (buf.length >= 50 || (listDone && buf.length) || idle) { await flush(listDone || idle); lastLen = buf.length; }
            else await sleep(300);
          }
          if (listErr) throw listErr;
        } else if (opts.source === 'taxon' && opts.taxonSrc?.src === 'wiki') {
          // A group in Wikipedia's taxonomy: every article whose automatic taxobox passes through its taxonomy
          // template (Template:Taxonomy/<name>), 500 a request. Each is then checked as usual.
          const g = opts.taxonSrc;
          let cont = {}, n = 0;
          while (cont && run === loadRun) {
            lstate.listing = `listing articles under ${g.name} in Wikipedia’s taxonomy (${fmt(n)} so far)`; renderSideSoon();
            const r = await en.get({ action: 'query', list: 'embeddedin', eititle: 'Template:Taxonomy/' + g.name, einamespace: 0, eilimit: 'max', ...cont });
            for (const pg of r.query?.embeddedin || []) {
              if (seenT.has(pg.title)) continue;
              seenT.add(pg.title); n++;
              const genus = /^[A-Z][a-z-]+ [a-z-]+/.test(pg.title) ? pg.title.split(' ')[0] : g.name;
              buf.push({ title: pg.title, group: genus });
              lstate.seen++;
            }
            cont = r.continue || null;
            await flush(false);
          }
          lstate.listing = null;
          if (run !== loadRun) return;
          await flush(true);
        } else if (opts.source === 'taxon') {
          // A taxonomic group on iNaturalist: its species with compatible research-grade photos (500 a request,
          // with their English Wikipedia article where iNaturalist knows it, else the species name), in taxonomic
          // order, so a family's genera come together.
          const g = opts.taxonSrc;
          if (!g) throw new Error('choose a taxonomic group under Source');
          const sp = [];
          for (let pg = 1; run === loadRun; pg++) {
            lstate.listing = `listing ${g.name}’s species with compatible photos on iNaturalist (${fmt(sp.length)} so far)`; renderSideSoon();
            const r = await inatGet(`https://api.inaturalist.org/v1/observations/species_counts?taxon_id=${g.id}&${LICENSE_PARAM}&quality_grade=research&per_page=500&page=${pg}`, 'normal');
            sp.push(...(r.results || []).map(x => x.taxon).filter(Boolean));
            if ((r.results || []).length < 500 || sp.length >= r.total_results) break;
          }
          lstate.listing = null;
          if (run !== loadRun) return;
          sp.sort((a, b) => (a.ancestry || '').localeCompare(b.ancestry || '') || a.name.localeCompare(b.name));
          for (const t of sp) {
            const w = /^https?:\/\/en\.wikipedia\.org\/wiki\/(.+)$/.exec(t.wikipedia_url || '');
            const title = w ? decodeURIComponent(w[1]).replace(/_/g, ' ') : t.name;
            if (seenT.has(title)) continue;
            seenT.add(title);
            buf.push({ title, group: t.name.split(' ')[0], inatHint: String(t.id), hintName: t.name });
            lstate.seen++;
            await flush(false);
            if (run !== loadRun) return;
          }
          await flush(true);
        } else if (opts.source === 'sent') {
          // Articles sent from Wikipedia mode: checked like any other, with saved results reused.
          const sl = sentList();
          for (const it of sl?.items || []) if (!seenT.has(it.title)) { seenT.add(it.title); buf.push({ title: it.title, group: 'from an iNaturalist search' }); lstate.seen++; }
          await flush(true);
        } else if (opts.source === 'all') {
          // Every taxon-infobox article without an image; articles already checked are passed over from saved results.
          // The list is built in the background (Wikipedia requests only) while batches are checked as they come in.
          lstate.step = 'listing taxon-infobox articles';
          let listDone = false, listErr = null;
          allNoImageList({
            alive: () => run === loadRun,
            gate: async () => { while (run === loadRun && (loadPaused || buf.length > 2000)) await sleep(500); },
            progress: m => { lstate.listing = m; renderSideSoon(); },
            // allNoImageList returns each title once, so seenT is not needed here: it used to hold a
            // second copy of every taxon-infobox article on the wiki.
            onTitles: ts => { for (const t of ts) buf.push({ title: t, group: 'articles without an image', boxed: true }); lstate.seen += ts.length; },
          }).then(l => { if (run === loadRun) { allData = l; lstate.listing = null; } }).catch(e => { listErr = e; }).finally(() => { listDone = true; });
          // Checked in batches as titles arrive; a short leftover is checked once the list has paused for 3 s.
          let lastAdd = Date.now(), lastLen = 0;
          while (run === loadRun && (!listDone || buf.length)) {
            if (buf.length !== lastLen) { lastLen = buf.length; lastAdd = Date.now(); }
            const idle = buf.length && Date.now() - lastAdd > 3000;
            if (buf.length >= (lstate.found ? 50 : 10) || (listDone && buf.length) || idle) { await flush(listDone || idle); lastLen = buf.length; }
            else await sleep(300);
          }
          if (listErr) throw listErr;
        } else {
          tree = await getTree();
          tree.known = new Set([...Object.keys(tree.info), ...tree.others]);
          for (const { cat, group } of treeOrder(tree)) if (!excl.has(cat)) await walk(cat, group, 0);
          // Optional sweep: every other request category (by place, by other subjects); only taxon-infobox articles are kept.
          if (opts.others) for (const c of tree.others) await walk(c, 'other request categories', 0);
        }
          await flush(true);
        await namePass(run);
      } catch (e) { log(e); if (run === loadRun) lstate.error = e.message || String(e); }
      if (run !== loadRun) return;
      lstate.done = true;
      flushCache();
      if (!card) show(); else renderSide();
    }

    // ----- a card's data: article, taxon, candidate photos (most faves first, then highest resolution) -----
    const prepStage = new Map();   // title → what its card is waiting for, shown while it loads
    // Tagged observers' photos last; then featured, highest resolution, most faves.
    const isKill = x => !!killers.of(x.obs?.user || x.twinObs?.user);
    // iNaturalist photos and Commons files sorted together: tagged observers last; then featured (iNaturalist), highest
    // resolution, most faves (iNaturalist).
    const candPixels = x => x.commons ? x.width * x.height : photoPixels(x.photo);
    const sortCands = cands => cands.sort((a, b) => (isKill(a) - isKill(b)) || (!!b.featured - !!a.featured) || candPixels(b) - candPixels(a)
      || (b.obs?.faves_count || 0) - (a.obs?.faves_count || 0));
    function prepare(item, priority = 'normal') {
      if (item.kind === 'body' && !preps.has(item.title)) {
        preps.set(item.title, (async () => {
          const art = await loadArticle(item.title);
          if (art.missing) return { drop: 'the article no longer exists' };
          const info = getInfoboxImage(art.text);
          if (!info) return { drop: 'no taxobox', mark: 'no taxobox' };
          if (info.kind !== 'none' || info.image2) return { drop: 'its infobox already has an image', mark: 'has image' };
          // Maps, range maps, diagrams and SVGs last.
          const files = listBodyFiles(art.text).sort((a, b) => BODY_MAP_RE.test(a.file) - BODY_MAP_RE.test(b.file));
          if (!files.length) return { drop: 'no images in the body any more' };
          return { art, files, body: true };
        })().catch(e => ({ error: e.message || String(e) })));
      }
      if (!preps.has(item.title)) {
        const stage = t => { prepStage.set(item.title, t); dbg(`card ${item.title} (${priority}): ${t}`); };
        preps.set(item.title, (async () => {
          stage('reading the article from Wikipedia');
          const art = await loadArticle(item.title);
          if (art.missing) return { drop: 'the article no longer exists' };
          const info = getInfoboxImage(art.text);
          if (!info) return { drop: 'no taxobox', mark: 'no taxobox' };
          if (info.kind !== 'none' || info.image2) return { drop: 'its infobox already has an image', mark: 'has image' };
          // The loader already found the taxon (same rules as the article dialog); older saved results lack it.
          const tx = item.taxon
            ? { qid: item.qid || art.qid, commonsCat: item.commonsCat || item.taxon.name, inatId: String(item.inat), via: item.via || 'wikidata', taxon: item.taxon }
            : (stage('finding the iNaturalist taxon'), await resolveArticleTaxon(art, art.title));
          if (!tx.inatId) return { drop: 'no iNaturalist taxon matches the infobox' };
          if (String(tx.inatId) !== String(item.inat)) item.inat = String(tx.inatId);
          if (!tx.taxon || !((tx.taxon.rank_level ?? 99) <= 10)) return { drop: `iNaturalist taxon ${tx.taxon?.name || tx.inatId} is a ${tx.taxon?.rank || 'taxon of unknown rank'}, above species` };
          stage(item.cardSaved ? 'reading saved photos' : 'fetching observations from iNaturalist');
          const got = await cardPhotos(item, tx.taxon, priority, item.wantAll);
          const hyb = articleIsHybrid(art);
          const cands = got.cands.filter(x => (!x.obs.taxon || isHybridTaxon(x.obs.taxon) === hyb) && !blocked.of(x.obs.user));
          // Taxa without usable iNaturalist photos aren't shown, whatever Commons has.
          if (!cands.length) return { drop: got.cands.some(x => blocked.of(x.obs.user)) ? 'only photos from blocked observers' : 'no usable iNaturalist photos' };
          // Files already on Commons for the taxon, shown with the iNaturalist photos (no upload needed).
          stage('reading the taxon’s Commons category');
          const cm = await queueCommonsFiles(tx.commonsCat || item.commonsCat, art, tx.taxon?.name || art.title).catch(e => { log('Commons files', e); return []; });
          // As in the article dialog: iNaturalist's featured photos for the taxon first (license as on the observation),
          // then highest resolution, then most faves on the observation.
          cands.push(...cm);
          if (cm.length && cands.length > cm.length) { stage('comparing iNaturalist photos with the Commons files'); await mergeTwins(cands); }
          for (let i = cands.length - 1; i >= 0; i--) if (cands[i].hidden) cands.splice(i, 1);
          sortCands(cands);
          if (!cands.length) return { drop: 'no compatibly licensed photos right now' };
          dbg(`card ${item.title}: ready, ${cands.length - cm.length} iNaturalist + ${cm.length} Commons photos${got.savedAt ? ' (saved)' : ''}`);
          return { art, info, tx, cands, savedAt: got.savedAt, total: got.total, commonsN: cm.length };
        })().then(r => { if (r.drop) dbg(`card ${item.title}: dropped, ${r.drop}`); return r; })
          .catch(e => { dbg(`card ${item.title}: error, ${e.message || e}`); return { error: e.message || String(e) }; }));
        while (preps.size > 30) preps.delete(preps.keys().next().value);
      }
      return preps.get(item.title);
    }
    const prefetch = () => visible().slice(0, 4).forEach((x, i) => prepare(x, i < 2 ? 'high' : 'normal'));

    // ----- a card's photos: fetched once and saved, so cards found overnight open without asking iNaturalist -----
    // Saved per taxon for CARD_DAYS: the best CARD_KEEP photos (featured, resolution, faves), with each observation
    // trimmed to what a card, its captions and the upload read. "Show all photos" on a card fetches the full list.
    const CARD_DAYS = 7, CARD_KEEP = 24;
    const cardKey = inat => `v3|${inat}|${opts.researchOnly ? 'rg' : 'all'}`;   // v3: top photos chosen by resolution before faves
    const slimObs = o => { const x = { ...trimObs(o) }; delete x.photos; delete x.observation_photos; return x; };
    // A taxon as saved with results: featured: the taxon page's photos; featuredOk: those with a compatible license there.
    function slimTaxon(t) {
      const tps = (t.taxon_photos || []).map(tp => tp.photo).filter(p => p?.id);
      return { id: t.id, name: t.name, rank: t.rank, rank_level: t.rank_level, ancestor_ids: t.ancestor_ids || [], featured: tps.map(p => p.id), featuredOk: tps.filter(p => p.license_code in LICENSES).map(p => p.id) };
    }
    async function fetchCardPhotos(inat, taxon, priority, card, handle, rg = true) {
      // A card you're waiting for gives up on a silent request after 20 s and asks again (twice) rather than
      // sitting out the usual 90 s timeout.
      const get = async url => {
        for (let tries = 0; ; tries++) {
          try { return await request('GET', url, { priority, timeout: card ? 20000 : undefined, handle }); }
          catch (e) { if (!(card && e.timedOut && tries < 2)) throw e; }
        }
      };
      const base = `https://api.inaturalist.org/v1/observations?taxon_id=${inat}&${LICENSE_PARAM}&photos=true`;
      const featured = new Set((taxon?.featured || (taxon?.taxon_photos || []).map(tp => tp.photo?.id) || []).map(String));
      const cands = [], seen = new Set();
      // only: keep just the observations holding one of these photos (all their compatible photos).
      const add = (r, only) => {
        for (const o of r.results || []) {
          const photos = o.observation_photos?.length ? o.observation_photos.map(x => x.photo) : (o.photos || []);
          if (only && !photos.some(p => only.has(String(p.id)))) continue;
          const so = slimObs(o);
          for (const p of photos) {
            if (!(p.license_code in LICENSES) || seen.has(String(p.id))) continue;
            seen.add(String(p.id));
            cands.push({ obs: so, photo: p, featured: featured.has(String(p.id)) });
          }
        }
      };
      if (rg) add(await get(`${base}${opts.researchOnly ? '&quality_grade=research' : ''}&order_by=votes&per_page=60`));
      // Featured photos (license compatible on the taxon page) that the search above didn't return: their observations,
      // with all their compatible photos, are looked up among the taxon's other compatible observations (one more request), so the license, grade,
      // observer and place come from the observation. Featured photos count whatever the observation's grade.
      const missing = new Set((taxon?.featuredOk || []).map(String).filter(id => !seen.has(id)));
      if (missing.size) {
        dbg(`taxon ${inat}: looking up ${missing.size} featured photo${missing.size === 1 ? '' : 's'} outside the research-grade results`);
        const r = await get(`${base}${opts.researchOnly ? '&quality_grade=needs_id,casual' : ''}&order_by=votes&per_page=200`).catch(e => { log('featured photos', e); return null; });
        if (r) add(r, missing);
      }
      sortCands(cands);
      return cands;
    }
    // One fetch per taxon at a time: a card opened while background saving is already fetching the same taxon shares
    // that request, moving it to high priority if it is still waiting its turn.
    const cardFetching = new Map();   // key → { p, handle }
    async function cardPhotos(item, taxon, priority, all) {
      if (!item.inat) return { cands: [], total: 0 };
      // No research-grade photos: only the taxon's featured photos can help. Older saved results don't say which
      // of those have a compatible license, so the taxon is read once (one iNaturalist request).
      if (!item.n) {
        if (taxon && taxon.featuredOk === undefined) {
          const r = await request('GET', `https://api.inaturalist.org/v1/taxa/${item.inat}`, { priority }).catch(e => { log('taxon photos', e); return null; });
          const t = r?.results?.[0];
          if (t) Object.assign(taxon, { featured: slimTaxon(t).featured, featuredOk: slimTaxon(t).featuredOk });
        }
        if (!taxon?.featuredOk?.length) return { cands: [], total: 0 };
      }
      const key = cardKey(item.inat);
      if (!all) {
        const saved = await qdb.getCard(key).catch(() => null);
        if (saved && Date.now() - saved.t < CARD_DAYS * 864e5) return { cands: saved.cands, savedAt: saved.t, total: saved.total };
        const f = cardFetching.get(key);
        if (f) {
          if (priority === 'high') f.handle.upgrade?.('high');
          dbg(`card ${item.title}: sharing the photo request already under way`);
          const got = await f.p;
          item.cardSaved = true;
          return { cands: got.slice(0, CARD_KEEP), total: got.length };
        }
      }
      const handle = {};
      const p = fetchCardPhotos(item.inat, taxon, priority, priority === 'high', handle, !!item.n);
      if (!all) cardFetching.set(key, { p, handle });
      let cands;
      try { cands = await p; } finally { if (cardFetching.get(key)?.p === p) cardFetching.delete(key); }
      const keep = { t: Date.now(), cands: cands.slice(0, CARD_KEEP), total: cands.length };
      qdb.putCard(key, keep).catch(e => log('card photos not saved', e));
      item.cardSaved = true;
      return all ? { cands, total: cands.length } : { cands: keep.cands, total: keep.total };
    }
    // ----- Commons files for a card: the taxon's Commons category (from Wikidata), filtered like the dialog's
    // Commons tab (hybrids, cultivars, other species by file name), without files the article already shows. -----
    async function queueCommonsFiles(cat, art, taxonName) {
      if (!cat) return [];
      const r = await commons.get({ action: 'query', generator: 'categorymembers', gcmtitle: 'Category:' + cat, gcmtype: 'file', gcmlimit: 30,
        prop: 'imageinfo', iiprop: 'url|size|mime', iiurlwidth: 800 });
      const pages = (r.query?.pages || []).filter(p => p.imageinfo && /^image\/(jpeg|png|webp|tiff)$/.test(p.imageinfo[0].mime || ''));
      const caps = {};
      if (pages.length) {
        try {
          const e = await commons.get({ action: 'wbgetentities', ids: pages.slice(0, 50).map(p => 'M' + p.pageid).join('|'), props: 'labels', languages: 'en' });
          for (const [id, ent] of Object.entries(e.entities || {})) caps[id] = ent.labels?.en?.value || '';
        } catch (err) { log('Commons captions failed', err); }
      }
      const maps = pages.length ? await mapFiles(pages.map(p => p.title)).catch(e => { log('map check', e); return new Set(); }) : new Set();
      // File pages (one request): maps by their description or caption are left out; without a Commons caption,
      // the file description is the caption.
      const rest = pages.filter(p => !maps.has(p.title.replace(/^File:/, '')));
      if (rest.length) {
        try {
          const texts = await commonsFileTexts(rest.map(p => p.title));
          for (const p of rest) {
            const text = texts.get(p.title);
            if (describesMap(text, caps['M' + p.pageid])) { maps.add(p.title.replace(/^File:/, '')); continue; }
            if (!caps['M' + p.pageid]) { const desc = commonsFileDescription(text); if (desc) caps['M' + p.pageid] = desc; }
          }
        } catch (e) { log('Commons descriptions failed', e); }
      }
      const hyb = articleIsHybrid(art), shown = new Set(listBodyFiles(art.text).map(f => normFile(f.file)));
      return pages.map(p => ({ commons: true, file: p.title.replace(/^File:/, ''), caption: caps['M' + p.pageid] || '', thumb: p.imageinfo[0].thumburl,
        width: p.imageinfo[0].width, height: p.imageinfo[0].height }))
        .filter(f => !shown.has(normFile(f.file)) && !maps.has(f.file) && !fileTaxonConflict(f.file, taxonName, hyb) && !BODY_MAP_RE.test(f.file))
        .sort((a, b) => b.width * b.height - a.width * a.height);
    }
    // The same picture as an iNaturalist photo and as a Commons file on one card (same proportions within 2%, small
    // versions alike: correlation 0.97+). Commons as large or larger: the iNaturalist photo is hidden and the Commons
    // file remembers it (twinObs, for {{iNaturalist}}). iNaturalist larger: the Commons file is hidden and the photo
    // remembers it (twin), so approving uploads the original over that file.
    async function mergeTwins(cands) {
      const inat = cands.filter(x => !x.commons && x.photo?.original_dimensions), cm = cands.filter(x => x.commons);
      for (const x of inat) {
        const d = x.photo.original_dimensions, ar = d.width / d.height;
        const near = cm.filter(f => !f.hidden && !f.twinObs && Math.abs(f.width / f.height - ar) / ar < 0.02);
        if (!near.length) continue;
        const mine = await cachedVec(x.photo.url.replace(/\/square\./, '/small.'));
        if (!mine) continue;
        for (const f of near) {
          const theirs = await cachedVec(commonsThumb(f.file, 160));
          const corr = theirs ? vecCorr(mine, theirs) : 0;
          if (corr < SAME_CORR) continue;
          dbg(`card: iNaturalist photo ${x.photo.id} is the same picture as ${f.file} (${corr.toFixed(3)})`);
          if (f.width * f.height >= d.width * d.height) { x.hidden = true; f.twinObs = x.obs; f.twinPhoto = x.photo; }
          else { f.hidden = true; x.twin = { file: f.file, width: f.width, height: f.height }; }
          break;
        }
      }
    }
    // Background: every card found gets its photos saved, one at a time at low priority, so it opens instantly later.
    // Pauses with the loader (Pause, and overnight's daily budget).
    const preloadQ = [];
    let preloading = false;
    async function preloadCards() {
      if (preloading) return;
      preloading = true;
      try {
        while (preloadQ.length) {
          while (loadPaused || overBudget()) await sleep(5000);
          const it = preloadQ.shift();
          if (!items.includes(it) || done[it.title] || rejected.has(it.title) || preps.has(it.title)) continue;
          const saved = await qdb.getCard(cardKey(it.inat)).catch(() => null);
          if (saved && Date.now() - saved.t < CARD_DAYS * 864e5) { it.cardSaved = true; lstate.preloaded = (lstate.preloaded || 0) + 1; continue; }
          try {
            dbg(`preload ${it.title}: fetching photos`);
            await cardPhotos(it, it.taxon, 'low');
            // Captions for the first few photos too, so a saved card needs no lookup before approving.
            const saved2 = await qdb.getCard(cardKey(it.inat)).catch(() => null);
            if (saved2) {
              for (const x of saved2.cands.slice(0, 3)) if (typeof x.obs._place !== 'string') x.obs._place = await placeText(x.obs, 'low').catch(() => undefined);
              for (const x of saved2.cands) { const y = saved2.cands.find(z => z.obs.id === x.obs.id && typeof z.obs._place === 'string'); if (y) x.obs._place = y.obs._place; }
              await qdb.putCard(cardKey(it.inat), saved2).catch(() => {});
            }
            lstate.preloaded = (lstate.preloaded || 0) + 1; renderSideSoon();
          }
          catch (e) { log('preload failed', it.title, e); dbg(`preload ${it.title}: failed, ${e.message || e}`); }
        }
      } finally { preloading = false; }
    }

    // ----- pacing: one approval job at a time, at least CONFIG.queueSaveGapSec apart -----
    let chain = Promise.resolve(), lastStart = 0, pending = 0;
    const paced = (fn, job) => {
      pending++; renderSide();
      const p = chain.catch(() => {}).then(async () => {
        if (job?.cancelled) return;                 // taken back with Previous before it started
        const wait = lastStart + CONFIG.queueSaveGapSec * 1000 - Date.now();
        if (wait > 0) await sleep(wait);
        if (job?.cancelled) return;
        lastStart = Date.now();
        if (job) job.started = true;
        return fn();
      }).finally(() => { pending--; renderSide(); });
      chain = p;
      return p;
    };


    // ----- approve: upload the chosen photo(s), write image / image2, then talk page, Wikidata, thanks -----
    async function approveJob(item, prep, picks, wantWikidata, wantThanks) {
      const toast = jobToast(`${item.title} · queue`, cSmall(picks[0]));
      const st = t => toast.set(esc(t));
      const entry = { obsId: picks.find(p => p.obs)?.obs.id || '', taxon: prep.tx.taxon?.name || item.title, kind: 'queue', uploaded: false };
      let msg = '';
      try {
        const files = [];
        for (const [n, p] of picks.entries()) {
          const pre = picks.length > 1 ? `Image ${n + 1} of ${picks.length}: ` : '';
          if (p.commons) {   // already on Commons: used as it is
            let extra = '';
            if (p.twinObs) { try { extra = await addInatTemplate(p.file, p.twinObs.id); } catch (e) { extra = ` · <span style="color:#d33">{{iNaturalist}} not added: ${esc(e.message || e)}</span>`; } }
            msg += `${msg ? '<br>' : ''}From Commons: <a href="${esc(commonsUrl(p.file))}" target="_blank">${esc(p.file)}</a>${extra}`;
            files.push({ file: p.file, caption: (p.caption || '').trim(), video: false, obs: p.twinObs || null });
            continue;
          }
          if (p.twin) {      // the same picture is on Commons, smaller: new version over it
            st(pre + 'uploading the larger original over the Commons file…');
            const up = await upgradeCommonsFile(p.twin.file, p.obs, p.photo, p.twin.width, p.twin.height);
            if (up) fileHow.set(howKey(p.twin.file), 'UPGRADED');
            let extra = '';
            try { extra = await addInatTemplate(p.twin.file, p.obs.id); } catch (e) { extra = ` · <span style="color:#d33">{{iNaturalist}} not added: ${esc(e.message || e)}</span>`; }
            msg += `${msg ? '<br>' : ''}${up ? 'Larger version uploaded over' : 'Used (featured, quality or valued image, not overwritten)'}: <a href="${esc(commonsUrl(p.twin.file))}" target="_blank">${esc(p.twin.file)}</a>${extra}`;
            files.push({ file: p.twin.file, caption: (p.caption || '').trim(), video: false, obs: p.obs });
            continue;
          }
          let convert = false, leaveOut = false;
          if (isGif(p.photo)) {
            st(pre + 'checking GIF length…');
            const g = await gifInfo(p.photo);
            const long = !g || g.ms > CONFIG.maxGifSeconds * 1000;
            if (long && g && canConvertGifs()) convert = true; else if (long) leaveOut = true;
          }
          const desc = p.caption ? commonsDescription(p.caption.trim()) : undefined;
          const r = convert ? await uploadConvertedGif(p.obs, p.photo, t => st(pre + t), desc, prep.tx.commonsCat)
            : await uploadToCommons(p.obs, p.photo, t => st(pre + t), desc, prep.tx.commonsCat);
          msg += `${msg ? '<br>' : ''}${r.uploaded ? 'Uploaded' : r.upgraded ? 'Same picture already on Commons; higher-resolution version uploaded over it:' : r.sameAs ? 'Same picture already on Commons (as large or larger), used:' : 'Already on Commons:'} <a href="${esc(commonsUrl(r.file))}" target="_blank">${esc(r.file)}</a>`;
          if (r.uploaded) {
            entry.uploaded = true;
            if (CONFIG.structuredData) {
              try { await addStructuredData(r.file, p.obs, p.photo, prep.tx.qid ? { qid: prep.tx.qid } : null, p.caption); }
              catch (e) { msg += `<br><span style="color:#d33">Structured data not added: ${esc(e.message || e)}</span>`; }
            }
          }
          if ((p.tone || p.crop) && r.video) msg += ' · <span style="color:#ac6600">not edited: converted to a video</span>';
          else if (p.tone || p.crop) {
            if (!r.uploaded) msg += ' · <span style="color:#ac6600">not edited: the file was already on Commons</span>';
            else try {
              const e2 = await retouchCommonsFile(r.file, uploadInfo(p.obs, p.photo).origUrl, t => st(pre + t), { tone: p.tone, crop: p.crop });
              msg += e2.html;
              if (e2.newFile) {
                r.file = e2.file;
                if (CONFIG.structuredData) try { await addStructuredData(r.file, p.obs, p.photo, prep.tx.qid ? { qid: prep.tx.qid } : null, p.caption); } catch (e) { log('structured data (crop)', e); }
              }
            } catch (e) { msg += `<br><span style="color:#d33">Edit not uploaded: ${esc(e.message || e)}</span>`; }
          }
          if (leaveOut) { msg += `<br><span style="color:#d33">GIF over ${CONFIG.maxGifSeconds} s that couldn’t be converted: left out of the infobox (MOS:ANIMATION).</span>`; continue; }
          files.push({ file: r.file, caption: (p.caption || '').trim(), video: !!r.video, obs: p.obs });
        }
        if (!files.length) throw new Error('Nothing to add to the infobox.');
        st('Updating Wikipedia…');
        msg += await withLock(prep.art.title, async () => {
          const art = await loadArticle(prep.art.title);
          const info = getInfoboxImage(art.text);
          if (!info) throw new Error('The taxobox is gone from the article.');
          if (info.kind !== 'none' || info.image2) return '<br><span style="color:#d33">The infobox got an image in the meantime: article left unchanged.</span>';
          const out = {};
          files.forEach((f, i) => { out[i === 0 ? 'image' : 'image2'] = { file: f.file, caption: f.caption, orig: null, replaced: true, raw: null }; });
          const obsIds = [...new Set(files.filter(f => f.obs).map(f => f.obs.id))];
          const summary = `Infobox image${files.length > 1 ? 's' : ''}: ${files.map(f => `[[:File:${f.file}]]`).join(', ')}`
            + (obsIds.length ? ` (iNaturalist observation${obsIds.length > 1 ? 's' : ''} ${obsIds.join(', ')})` : ' (from Commons)');
          const edit = await saveArticle(art, writeSlots(art.text, out), summary.slice(0, 480));
          Object.assign(entry, { revid: edit.newrevid, article: art.title, firstImage: true, file: files.map(f => f.file).join(', '),
            action: files.length > 1 ? 'infobox images (image + image2)' : 'infobox image' });
          return `<br>Saved — <a href="https://en.wikipedia.org/w/index.php?diff=${edit.newrevid}" target="_blank">diff</a>`;
        });
        if (entry.revid && CONFIG.clearTalkFlags) {
          try { const t = await clearTalkPhotoFlags(entry.article, entry.revid); if (t) { entry.talkRevid = t.revid; msg += `<br>Removed ${esc(t.removed.join(', '))} from the talk page.`; } }
          catch (e) { msg += `<br><span style="color:#d33">Talk page not updated: ${esc(e.message || e)}</span>`; }
        }
        if (entry.revid && wantWikidata && (prep.tx.via || item.via) === 'name' && (prep.tx.qid || item.qid) && prep.tx.taxon?.id) {
          try { const w = await addInatIdToWikidata(prep.tx.qid || item.qid, prep.tx.taxon); if (w.html) msg += '<br>' + w.html; if (w.claim) entry.wdIdClaim = w.claim; }
          catch (e) { msg += `<br><span style="color:#d33">Wikidata iNaturalist ID: ${esc(e.message || e)}</span>`; }
        }
        if (entry.revid && wantWikidata) {
          try { const w = await addToWikidata(item.inat, files[0].file, files[0].obs?.id, prep.tx.qid || item.qid, files[0].video ? 'P10' : 'P18'); msg += '<br>' + w.html; entry.wdQ = w.qid; entry.wdClaim = w.claim; }
          catch (e) { msg += `<br><span style="color:#d33">Wikidata: ${esc(e.message || e)}</span>`; }
        }
        if (entry.revid && wantThanks) {
          for (const id of new Set(files.filter(f => f.obs).map(f => f.obs.id))) {
            if (activity.all().some(e => String(e.obsId) === String(id) && e.thanked)) continue;
            try { await thankObserver(id, entry.article); entry.thanked = true; } catch (e) { msg += `<br><span style="color:#d33">Thank-you comment not posted on ${id}: ${esc(e.message || e)}</span>`; }
          }
        }
        activity.add(entry);
        if (entry.revid) { done[item.title] = 'approved'; lsSet(QDONE, done); usedObservers.credit(picks.filter(p => p.obs).map(p => p.obs.user)); }
        toast.done(msg, true);
      } catch (e) {
        log(e);
        skipped.delete(item.title);    // back in the queue
        toast.done(`<span style="color:#d33">Error: ${esc(e.message || e)}</span>${msg ? '<br>' + msg : ''}<br>The article is back in the queue.`, false);
        renderSide();
      }
    }


    // ----- layout -----
    app.innerHTML = `<div style="display:grid;grid-template-columns:230px minmax(0,1fr);gap:18px;align-items:start">
        <div data-side style="position:sticky;top:10px;display:flex;flex-direction:column;gap:10px;font-size:13px"></div>
        <div data-main></div></div>`;
    const side = app.querySelector('[data-side]'), main = app.querySelector('[data-main]');

    let sideT = null;
    const renderSideSoon = () => { if (!sideT) sideT = setTimeout(() => { sideT = null; renderSide(); if (!card && view === 'queue') waiting(); }, 300); };
    function waiting() {
      const ls = lstate;
      main.innerHTML = `<div style="${box};padding:16px">${!ls ? 'Starting…'
        : ls.error ? `<span style="color:#d33">Loading stopped: ${esc(ls.error)}</span> ${btn('data-reload2', 'Retry')}`
        : !ls.done && loadPaused ? `Loading is paused (${fmt(ls.checked)} of ${fmt(ls.seen)} checked). Resume it in the sidebar.`
        : !ls.done ? `Checking articles… ${fmt(ls.checked)} of ${fmt(ls.seen)} found so far${opts.source !== 'cats' ? '' : `, in ${fmt(ls.cats)} categor${ls.cats === 1 ? 'y' : 'ies'}`}${ls.reading ? ` (reading ${esc(ls.reading)})` : ''}. Cards appear as soon as one has compatible photos.`
          + `<div style="margin-top:6px;font-size:12px;color:#54595d">Now: ${esc(ls.step || 'reading the category')}${ls.failed ? ` · ${fmt(ls.failed)} couldn’t be checked (${esc(ls.lastError)})` : ''}</div>`
          + (inatPausedUntil > Date.now() ? `<div style="margin-top:4px;font-size:12px;color:#ac6600">iNaturalist is limiting requests (HTTP 429, ${inatLimitHits} time${inatLimitHits === 1 ? '' : 's'} this session): waiting ${Math.ceil((inatPausedUntil - Date.now()) / 1000)} s before trying again. If this keeps happening, the daily limit may be used up; it resets within a day.</div>` : '')
        : 'Nothing left in these categories with these filters.'}
        ${hist.length ? `<div style="margin-top:10px">${btn('data-wpv', '← Previous card <span style="color:#72777d">B</span>')}</div>` : ''}</div>`;
      main.querySelector('[data-wpv]')?.addEventListener('click', previous);
      const r = main.querySelector('[data-reload2]');
      if (r) r.onclick = () => load();
    }
    function renderSide() {
      if (view === 'undo') return;
      if (view === 'tree') {
        side.innerHTML = `<div style="color:#54595d">All biota request categories are open and ticked. Untick what you don’t want (unticking a category unticks everything under it), then load.</div>
          <div style="color:#54595d;font-size:12px">${fmt(Object.values(done).filter(v => v === 'approved').length)} approved so far · ${fmt(rejected.size)} rejected · <a href="#" data-undov>Review and undo edits</a></div>`;
        side.querySelector('[data-undov]').onclick = e => { e.preventDefault(); showUndo(); };
        return;
      }
      const vis = visible();
      const groups = [...new Set(items.map(x => x.group))].sort();
      const ls = lstate || { checked: 0, found: 0, seen: 0, cats: 0, done: true };
      side.innerHTML = `
        <div style="background:#eaecf0;border-radius:4px;padding:10px 12px">
          <div style="color:#54595d;font-size:12px">In queue</div>
          <div style="font-size:24px;font-weight:bold">${fmt(vis.length)}</div>
          <div style="color:#54595d;font-size:12px">${ls.found ? `<div style="color:#54595d;font-size:12px">Photos saved for ${fmt(Math.min(ls.preloaded || 0, ls.found))} of ${fmt(ls.found)} cards${(ls.preloaded || 0) < ls.found && !loadPaused ? '…' : ''}</div>` : ''}${ls.deferredN ? `<div style="color:#54595d;font-size:12px">${fmt(ls.deferredN)} waiting for a name match (second pass, after the rest)</div>` : ''}${ls.done ? 'All loaded' : loadPaused ? 'Paused by you' : ls.paused ? 'Paused (25 ready ahead)' : 'Loading'}: ${fmt(ls.checked)} of ${fmt(ls.seen)} articles checked${ls.done || ls.paused || loadPaused ? '' : '…'} · ${fmt(ls.found)} with photos</div>
          ${ls.why || ls.found ? (() => {
            const w = Object.entries(ls.why || {}).sort((a, b) => b[1] - a[1]);
            const gone = items.filter(x => done[x.title] || rejected.has(x.title) || skipped.has(x.title)).length;
            const low = items.filter(x => !(x.kind === 'body' || x.commonsOnly || x.fo || x.n >= opts.minN)).length;
            const hid = items.filter(x => opts.groups[x.group] === false).length;
            return `<details style="font-size:12px;color:#54595d;margin-top:2px"><summary style="cursor:pointer">Why not more cards</summary>${w.map(([d, n]) => `<div>${fmt(n)} · ${esc(d)}</div>`).join('')}${gone ? `<div>${fmt(gone)} · already approved, rejected or skipped</div>` : ''}${low ? `<div>${fmt(low)} · fewer observations than the minimum set below</div>` : ''}${hid ? `<div>${fmt(hid)} · in groups you've hidden</div>` : ''}</details>`;
          })() : ''}
          ${ls.done ? '' : `<div style="margin-top:6px;display:flex;gap:6px;flex-wrap:wrap">${btn('data-pause', loadPaused ? '▶ Resume loading' : '⏸ Pause loading', 'padding:3px 10px;font-size:12px')}${btn('data-night', overnight ? '☀ Stop overnight' : '🌙 Overnight', 'padding:3px 10px;font-size:12px' + (overnight ? ';background:#36c;border-color:#36c;color:#fff' : ''))}</div>`}
          ${overnight ? `<div style="color:#54595d;font-size:12px;margin-top:4px">Overnight: checking past 25 ready · iNaturalist requests in the past 24 h: <b>${fmt(inatRequests24h())}</b> of ${fmt(OVERNIGHT_BUDGET)}${overBudget() ? ' · <b style="color:#ac6600">budget reached; continues as it frees up</b>' : ''}${navigator.wakeLock ? (wakeLock ? ' · screen kept awake' : ' · keep this tab in front to keep the screen awake') : ' · this browser can’t keep the screen awake: set the computer not to sleep'}</div>` : ''}
          ${ls.failed ? `<div style="color:#d33;font-size:12px">${fmt(ls.failed)} couldn’t be checked (${esc(ls.lastError)}); they’ll be retried next time.</div>` : ''}
          ${ls.error ? `<div style="color:#d33;font-size:12px">Loading stopped: ${esc(ls.error)} · <a href="#" data-reload>Retry</a></div>` : ''}
        </div>
        <div><b>Source</b> · <a href="#" data-tree>change</a><div style="color:#54595d;font-size:12px">${opts.source === 'taxon' ? (ls.listing ? esc(ls.listing[0].toUpperCase() + ls.listing.slice(1)) + '…' : (opts.taxonSrc?.src === 'wiki' ? `Articles under ${esc(opts.taxonSrc.name)} (Wikipedia’s taxonomy)` : `Species of ${esc(opts.taxonSrc?.name || '?')} with compatible photos`)) + '<div data-txnav style="margin-top:4px"></div>' : opts.source === 'sent' ? (() => { const sl = sentList(); return sl ? `${fmt(sl.items.length)} articles sent from <a href="${esc(sl.search)}" target="_blank">an iNaturalist search</a> on ${new Date(sl.at).toLocaleString()}` : 'Articles sent from Wikipedia mode'; })() : opts.source === 'body' ? (ls.listing ? esc(ls.listing[0].toUpperCase() + ls.listing.slice(1)) + '…' : allData ? `${fmt(allData.imgTitles?.length || 0)} taxon-infobox articles with a picture, checked for an empty infobox` : 'Articles with a picture in the body but not in the infobox') : opts.source === 'all' ? (ls.listing ? esc(ls.listing[0].toUpperCase() + ls.listing.slice(1)) + '…' : allData ? `All ${fmt(allData.titles.length)} taxon-infobox articles without an image (of ${fmt(allData.total)}; list from ${new Date(allData.t).toLocaleDateString()})` : 'All taxon-infobox articles without an image') : treeData ? `${fmt(Object.keys(treeData.info).filter(c => !excl.has(c)).length)} of ${fmt(Object.keys(treeData.info).length)} biota categories${opts.others ? ` + ${fmt(treeData.others.length)} other request categories` : ''}` : esc(treeMsg || 'Listing request categories…')}${ls.noBox && opts.source !== 'all' ? ` · ${fmt(ls.noBox)} pages without a taxon infobox skipped` : ''}</div></div>
        <div style="color:#54595d">${fmt(Object.values(done).filter(v => v === 'approved').length)} approved · ${fmt(rejected.size)} rejected${pending ? ` · <b style="color:#36c">${pending} saving</b>` : ''}</div>
        ${groups.length > 1 ? `<div style="max-height:220px;overflow-y:auto"><b>Show</b>${groups.map(g => `<label style="display:flex;gap:6px;align-items:center;margin-top:3px"><input type="checkbox" data-g="${esc(g)}" ${opts.groups[g] !== false ? 'checked' : ''}> ${esc(g)} <span style="color:#72777d">(${fmt(items.filter(x => x.group === g).length)})</span></label>`).join('')}</div>` : ''}
        <label style="display:block">Min. compatible research-grade observations: <b data-minv>${opts.minN}</b>
          <input data-min type="range" min="1" max="50" step="1" value="${opts.minN}" style="width:100%"></label>
        <label style="display:flex;gap:6px;align-items:center"><input type="checkbox" data-ro ${opts.researchOnly ? 'checked' : ''}> Research-grade photos only</label>
        <label>Order <select data-sort style="margin-left:4px"><option value="load" ${opts.sort === 'load' ? 'selected' : ''}>As loaded</option><option value="n" ${opts.sort === 'n' ? 'selected' : ''}>Most observations first</option><option value="az" ${opts.sort === 'az' ? 'selected' : ''}>A–Z</option></select></label>
        <div style="color:#54595d;font-size:12px"><a href="#" data-undov>Review and undo edits</a> · <a href="#" data-capsv>Fill missing captions</a> · ${rejected.size ? `<a href="#" data-unrej>Clear rejections</a> · ` : ''}<a href="#" data-recheck title="Saved results are reused for ${QCACHE_DAYS} days, also after script updates">Recheck everything</a>${ls.saved ? ` · ${fmt(ls.saved)} from saved results` : ''}</div>
        <div style="color:#54595d;font-size:12px">Keys: <b>A</b> approve · <b>R</b> reject · <b>S</b> skip · <b>B</b> back to the previous card · <b>D</b>/<b>M</b>/<b>L</b>/<b>G</b> caption: deceased individual / mating / larva (caterpillar, tadpole, grub or maggot where those apply) / damage caused by (again to undo) · <b>K</b> tag the main photo’s observer as having killed animals (again to untag) · <b>X</b> block the main photo’s observer · <b>←/→/↑/↓</b> or <b>1–9</b> photo · <b>Shift+1–9</b> or drag onto the preview: second photo (image2) · <b>C</b> caption · drag a photo's edge to crop it (lossless for JPEG; × on the label undoes it) · <b>T</b> / <b>Shift+T</b> tone correction of the main / second photo (ImageMagick, removes colour casts; sliders under the preview set strength, colour-cast removal, clipping, midtones and saturation, and your last settings are kept; T again for the original. Approving with it on uploads the original, then the correction over it)</div>
        ${(() => { const bs = blocked.list(); return bs.length ? `<details data-bd ${blockOpen ? 'open' : ''} style="font-size:12px;color:#54595d"><summary style="cursor:pointer">Blocked observers (${bs.length})</summary>${bs.map(b => `<div>${b.login ? `<a href="https://www.inaturalist.org/people/${esc(b.login)}" target="_blank">${esc(b.name || b.login)}</a>` : `<a href="https://www.inaturalist.org/people/${esc(b.id)}" target="_blank">${esc(b.name || b.id)}</a>`}${b.reason ? ` · ${esc(b.reason)}` : ''} · <a href="#" data-unblock="${esc(b.id)}">unblock</a></div>`).join('')}</details>` : ''; })()}
        ${(() => { const us = Object.values(usedObservers.all()).sort((a, b) => b.n - a.n); return us.length ? `<details data-ud ${usedOpen ? 'open' : ''} style="font-size:12px;color:#54595d"><summary style="cursor:pointer">Most-used observers (${us.length})</summary>${us.slice(0, 30).map(u => `<div><a href="https://www.inaturalist.org/people/${esc(u.login)}" target="_blank">${esc(u.login)}</a> · ${u.n} photo${u.n === 1 ? '' : 's'}</div>`).join('')}${us.length > 30 ? `<div>… and ${us.length - 30} more</div>` : ''}</details>` : ''; })()}
        <details data-dbg ${dbgOpen ? 'open' : ''} style="font-size:12px;color:#54595d"><summary style="cursor:pointer">Debug log</summary>
          <div data-dbginfo style="margin:4px 0"></div>
          <a href="#" data-dbgcopy>Copy log</a>
          <pre data-dbgpre style="max-height:320px;overflow:auto;white-space:pre-wrap;word-break:break-all;font:10.5px/1.35 monospace;background:#f8f9fa;border:1px solid #eaecf0;padding:4px;margin-top:4px">${esc(DBG.slice(-200).reverse().join('\n'))}</pre></details>
        ${(() => { const ks = Object.values(killers.all()); return ks.length ? `<details data-kd ${killOpen ? 'open' : ''} style="font-size:12px;color:#54595d"><summary style="cursor:pointer">Observers tagged as killers (${ks.length})</summary>${ks.sort((a, b) => b.t - a.t).map(k => `<div><a href="https://www.inaturalist.org/people/${esc(k.login)}" target="_blank">${esc(k.login)}</a> · <a href="https://www.inaturalist.org/observations/${esc(k.obs)}" target="_blank">obs. ${esc(k.obs)}</a></div>`).join('')}</details>` : ''; })()}
        ${autoNotes.length ? `<div style="color:#54595d;font-size:12px">Removed automatically: ${autoNotes.slice(-5).map(esc).join('; ')}</div>` : ''}`;
      side.querySelector('[data-tree]').onclick = e => { e.preventDefault(); view = 'tree'; showTree(); };
      const txn = side.querySelector('[data-txnav]');
      if (txn && opts.taxonSrc) taxonNav(txn, opts.taxonSrc, t => { opts.taxonSrc = t; saveOpts(); view = 'queue'; load(); });
      side.querySelector('[data-undov]').onclick = e => { e.preventDefault(); showUndo(); };
      side.querySelector('[data-capsv]').onclick = e => { e.preventDefault(); showCaptions(); };
      const pb = side.querySelector('[data-pause]');
      if (pb) pb.onclick = () => { loadPaused = !loadPaused; renderSide(); if (!card && view === 'queue') waiting(); };
      side.querySelector('[data-kd]')?.addEventListener('toggle', e => { killOpen = e.target.open; });
      side.querySelector('[data-dbg]')?.addEventListener('toggle', e => { dbgOpen = e.target.open; });
      side.querySelector('[data-ud]')?.addEventListener('toggle', e => { usedOpen = e.target.open; });
      side.querySelector('[data-bd]')?.addEventListener('toggle', e => { blockOpen = e.target.open; });
      side.querySelectorAll('[data-unblock]').forEach(a => { a.onclick = e => { e.preventDefault(); if (confirm('Unblock this observer?')) { blocked.remove(a.dataset.unblock); renderSide(); } }; });
      const dc = side.querySelector('[data-dbgcopy]');
      if (dc) dc.onclick = e => { e.preventDefault(); navigator.clipboard?.writeText(schedulerState() + '\n' + DBG.join('\n')).then(() => { dc.textContent = 'Copied'; setTimeout(() => { dc.textContent = 'Copy log'; }, 1500); }); };
      const nb = side.querySelector('[data-night]');
      if (nb) nb.onclick = () => setOvernight(!overnight);
      side.querySelectorAll('[data-g]').forEach(cb => { cb.onchange = () => { opts.groups[cb.dataset.g] = cb.checked; saveOpts(); if (!card || !visible().includes(card.item)) { card = null; show(); } else renderSide(); }; });
      const mn = side.querySelector('[data-min]');
      mn.oninput = () => { side.querySelector('[data-minv]').textContent = mn.value; };
      mn.onchange = () => { opts.minN = +mn.value; saveOpts(); card = null; show(); };
      side.querySelector('[data-ro]').onchange = e => { opts.researchOnly = e.target.checked; saveOpts(); preps.clear(); card = null; show(); };
      side.querySelector('[data-sort]').onchange = e => { opts.sort = e.target.value; saveOpts(); renderSide(); };
      const ur = side.querySelector('[data-unrej]');
      if (ur) ur.onclick = e => { e.preventDefault(); if (confirm(`Put ${rejected.size} rejected articles back in the queue?`)) { rejected.clear(); lsSet(QREJ, []); show(); } };
      side.querySelector('[data-recheck]').onclick = async e => {
        e.preventDefault();
        if (!confirm('Forget all saved check results and check every article again?')) return;
        for (const k of Object.keys(cache)) delete cache[k];
        dirty.clear();
        await qdb.clear().catch(err => log(err));
        load();
      };
      const rl = side.querySelector('[data-reload]');
      if (rl) rl.onclick = e => { e.preventDefault(); load(); };
    }

    // ----- category tree: every request category, all open, all ticked unless you untick -----
    const closed = new Set();
    let treeFilter = '';
    function showTreeProgress() {
      const el = main.querySelector('[data-tr]');
      if (el && !treeData) el.innerHTML = `<div style="color:#72777d">${esc(treeMsg || 'Listing request categories…')}</div>`;
    }
    // ----- taxonomic group: choosing one, and moving to its parent or children -----
    // Taxa are read from iNaturalist (one request each, kept for the session): name, rank, ancestors and children.
    const taxonInfo = new Map(), taxonInfoDone = new Map();
    const getTaxonInfo = id => {
      if (!taxonInfo.has(String(id))) taxonInfo.set(String(id), inatGet(`https://api.inaturalist.org/v1/taxa/${id}`, 'high').then(r => {
        const t = r.results?.[0];
        if (!t) throw new Error('taxon not found');
        const slim = x => ({ id: x.id, name: x.name, rank: x.rank, common: x.preferred_common_name || '' });
        return { ...slim(t), ancestors: (t.ancestors || []).filter(a => a.rank !== 'stateofmatter').map(slim),
          children: (t.children || []).filter(c => c.is_active !== false).sort((a, b) => (b.observations_count || 0) - (a.observations_count || 0)).map(x => ({ ...slim(x), obs: x.observations_count || 0 })) };
      }).then(info => { taxonInfoDone.set(String(id), info); return info; }).catch(e => { taxonInfo.delete(String(id)); throw e; }));
      return taxonInfo.get(String(id));
    };
    // Wikipedia's taxonomy: Template:Taxonomy/<name> pages (rank, parent, link). Ancestors come from the template
    // page itself, which lists them (one request); children from a search for templates naming it as parent.
    const wikiTax = new Map();   // name → { rank, parent } | null
    const taxNorm = x => String(x || '').replace(/_/g, ' ').split('/')[0].trim().toLowerCase();
    async function readWikiTax(names) {
      const need = [...new Set(names)].filter(n => n && !wikiTax.has(n));
      for (let k = 0; k < need.length; k += 50) {
        const part = need.slice(k, k + 50);
        const r = await en.get({ action: 'query', prop: 'revisions', rvprop: 'content', rvslots: 'main', titles: part.map(n => 'Template:Taxonomy/' + n).join('|') });
        const back = new Map((r.query?.normalized || []).map(x => [x.to, x.from]));
        for (const pg of r.query?.pages || []) {
          const n = (back.get(pg.title) || pg.title).replace(/^Template:Taxonomy\//, '');
          const text = pg.revisions?.[0]?.slots?.main?.content;
          const g = k2 => ((text || '').match(new RegExp('\\|\\s*' + k2 + '\\s*=\\s*([^|}\\n]*)')) || [])[1]?.trim() || '';
          wikiTax.set(n, text == null ? null : { rank: g('rank'), parent: g('parent') });
        }
        for (const n of part) if (!wikiTax.has(n)) wikiTax.set(n, null);
      }
    }
    async function wikiTaxonInfo(name) {
      await readWikiTax([name]);
      const me = wikiTax.get(name);
      if (!me) throw new Error(`Wikipedia has no taxonomy template for ${name}`);
      const node = (n, rank) => ({ id: 'w:' + n, name: n, rank: rank || wikiTax.get(n)?.rank || '', common: '', src: 'wiki' });
      // Ancestors: the template page links to them all; they're read together (50 a request) and the chain is then
      // followed through parent= (any missing link is read on its own).
      try {
        const r = await en.get({ action: 'parse', page: 'Template:Taxonomy/' + name, prop: 'links', disablelimitreport: 1 });
        const linked = (r.parse?.links || []).map(l => l.title || l['*']).filter(t => /^Template:Taxonomy\//.test(t || '')).map(t => t.replace(/^Template:Taxonomy\//, '')).filter(n => !n.includes('/'));
        await readWikiTax(linked.slice(0, 200));
      } catch (e) { log('taxonomy ancestors', e); }
      const anc = [];
      for (let p = me.parent, guard = 0, seen = new Set([name]); p && guard < 80 && !seen.has(p); guard++) {
        seen.add(p);
        if (!wikiTax.has(p)) await readWikiTax([p]);
        const x = wikiTax.get(p);
        if (!x) break;
        anc.unshift(node(p, x.rank)); p = x.parent;
      }
      const r = await en.get({ action: 'query', list: 'search', srnamespace: 10, srlimit: 500, srprop: '', srsearch: `insource:"parent=${name}" prefix:Template:Taxonomy/` }).catch(e => { log('taxonomy children', e); return null; });
      const kidNames = (r?.query?.search || []).map(x => x.title.replace(/^Template:Taxonomy\//, '')).filter(k => !k.includes('/'));
      await readWikiTax(kidNames);
      const kids = kidNames.filter(k => taxNorm(wikiTax.get(k)?.parent) === taxNorm(name)).sort().map(k => ({ ...node(k), obs: 0 }));
      return { ...node(name, me.rank), ancestors: anc, children: kids };
    }
    const txLabel = t => `${['genus', 'species', 'subgenus', 'subspecies', 'variety'].includes(t.rank) ? `<i>${esc(t.name)}</i>` : esc(t.name)}`;
    // el: where to draw; onPick(taxon): a taxon was chosen (from the search, an ancestor or a child).
    async function taxonNav(el, t, onPick, compact = true) {
      let info = taxonInfoDone.get(String(t.id));
      if (!info) el.innerHTML = '<span style="color:#72777d;font-size:12px">Reading the taxonomy…</span>';
      try {
        if (!info && t.src === 'wiki') {   // one reading per group, shared by every caller
          if (!taxonInfo.has(String(t.id))) taxonInfo.set(String(t.id), wikiTaxonInfo(t.name).then(i => { taxonInfoDone.set(String(t.id), i); return i; }).catch(e => { taxonInfo.delete(String(t.id)); throw e; }));
          info = await taxonInfo.get(String(t.id));
        }
        info ||= await getTaxonInfo(t.id);
      } catch (e) { el.innerHTML = `<span style="color:#d33;font-size:12px">${esc(e.message || e)}</span>`; return; }
      const link = x => `<a href="#" data-txgo="${esc(x.id)}" title="${esc(x.rank)}${x.common ? ' · ' + esc(x.common) : ''}">${txLabel(x)}</a>`;
      const kids = info.children, shown = compact ? kids.slice(0, 40) : kids;
      el.innerHTML = `<div style="font-size:12px;color:#54595d;line-height:1.6">${info.ancestors.map(link).join(' › ')}${info.ancestors.length ? ' › ' : ''}<b style="color:#202122">${txLabel(info)}</b> <span style="color:#72777d">${esc(info.rank)}${info.common ? ' · ' + esc(info.common) : ''}</span>
        ${info.ancestors.length ? ` · <a href="#" data-txgo="${esc(info.ancestors[info.ancestors.length - 1].id)}">↑ parent</a>` : ''} · <span style="color:#72777d">${t.src === 'wiki' ? `Wikipedia’s taxonomy (<a href="${esc(enUrl('Template:Taxonomy/' + info.name))}" target="_blank">template</a>)` : 'iNaturalist’s taxonomy'}</span></div>
        ${kids.length ? `<div style="font-size:12px;color:#54595d;margin-top:3px;max-height:${compact ? '150px' : '240px'};overflow-y:auto">${kids.length} ${kids.length === 1 ? 'child' : 'children'}: ${shown.map(c => `${link(c)}${c.obs ? `<span style="color:#a2a9b1"> ${fmt(c.obs)}</span>` : ''}`).join(' · ')}${shown.length < kids.length ? ` · <a href="#" data-txall>all ${kids.length}</a>` : ''}</div>` : '<div style="font-size:12px;color:#72777d">No child taxa.</div>'}`;
      const pool = new Map([...info.ancestors, ...kids].map(x => [String(x.id), x]));
      el.querySelectorAll('[data-txgo]').forEach(a => { a.onclick = e => { e.preventDefault(); const x = pool.get(a.dataset.txgo); onPick({ id: x.id, name: x.name, rank: x.rank, common: x.common, ...(x.src ? { src: x.src } : {}) }); }; });
      el.querySelector('[data-txall]')?.addEventListener('click', e => { e.preventDefault(); taxonNav(el, t, onPick, false); });
    }
    function taxonPicker(el, onPick) {
      if (!el) return;
      const sys = () => opts.taxSys === 'wiki' ? 'wiki' : 'inat';
      el.innerHTML = `<div style="font-size:12px;color:#54595d;margin-bottom:3px">Taxonomy:
          <label><input type="radio" name="txsys" value="inat" ${sys() === 'inat' ? 'checked' : ''}> iNaturalist’s (its species with compatible photos)</label>
          <label style="margin-left:8px"><input type="radio" name="txsys" value="wiki" ${sys() === 'wiki' ? 'checked' : ''}> Wikipedia’s (every article whose automatic taxobox is under the group)</label></div>
        <input data-txq type="search" style="padding:4px 8px;border:1px solid #a2a9b1;border-radius:3px;width:320px;max-width:100%">
        <div data-txres style="font-size:12px"></div><div data-txcur style="margin-top:4px"></div>`;
      const q = el.querySelector('[data-txq]'), res = el.querySelector('[data-txres]'), cur = el.querySelector('[data-txcur]');
      const ph = () => { q.placeholder = sys() === 'wiki' ? 'Scientific name, as in Wikipedia’s taxonomy (e.g. Caridea)' : 'Search iNaturalist taxa (e.g. Lycaenidae, frogs)'; };
      ph();
      el.querySelectorAll('[name=txsys]').forEach(r => { r.onchange = () => { opts.taxSys = r.value; saveOpts(); ph(); res.innerHTML = ''; if (q.value.trim().length >= 2) q.oninput(); }; });
      const choose = t => { res.innerHTML = ''; q.value = ''; onPick(t); if (cur.isConnected) taxonNav(cur, t, choose, false); };
      if (opts.taxonSrc) taxonNav(cur, opts.taxonSrc, choose, false);
      let timer = null, seq = 0;
      q.oninput = () => {
        clearTimeout(timer);
        const v = q.value.trim();
        if (v.length < 2) { res.innerHTML = ''; return; }
        timer = setTimeout(async () => {
          const my = ++seq;
          let list;
          if (sys() === 'wiki') {
            // Taxonomy templates whose name starts with what was typed.
            const r = await en.get({ action: 'query', list: 'allpages', apnamespace: 10, aplimit: 12, apprefix: 'Taxonomy/' + v[0].toUpperCase() + v.slice(1) }).catch(() => null);
            if (my !== seq || !r) return;
            const names = (r.query?.allpages || []).map(x => x.title.replace(/^Template:Taxonomy\//, '')).filter(n => !n.includes('/'));
            await readWikiTax(names).catch(() => {});
            if (my !== seq) return;
            list = names.filter(n => wikiTax.get(n)).map(n => ({ id: 'w:' + n, name: n, rank: wikiTax.get(n).rank, common: '', src: 'wiki' }));
          } else {
            const r = await inatGet(`https://api.inaturalist.org/v1/taxa/autocomplete?q=${encodeURIComponent(v)}&per_page=10&is_active=true`, 'high').catch(() => null);
            if (my !== seq || !r) return;
            list = (r.results || []).map(x => ({ id: x.id, name: x.name, rank: x.rank, common: x.preferred_common_name || '' }));
          }
          res.innerHTML = list.map(x => `<div><a href="#" data-txc="${esc(x.id)}">${txLabel(x)}</a> <span style="color:#72777d">${esc(x.rank)}${x.common ? ' · ' + esc(x.common) : ''}</span></div>`).join('') || '<span style="color:#72777d">No match.</span>';
          res.querySelectorAll('[data-txc]').forEach(a => { a.onclick = e => { e.preventDefault(); choose(list.find(x => String(x.id) === a.dataset.txc)); }; });
        }, 300);
      };
      q.onkeydown = e => e.stopPropagation();
    }
    async function showTree() {
      card = null;
      renderSide();
      main.innerHTML = `<div style="${box};padding:14px 16px">
        <div style="display:flex;justify-content:space-between;align-items:center;gap:8px;margin-bottom:8px;flex-wrap:wrap">
          <span>${loadRun ? `<a href="#" data-tback>← Back to the queue</a> · ` : ''}<b>Source</b></span>
          <span style="display:flex;gap:6px;align-items:center;flex-wrap:wrap">
            <input data-f type="search" placeholder="Filter (e.g. plants, fish)" value="${esc(treeFilter)}" style="padding:5px 8px;border:1px solid #a2a9b1;border-radius:3px;width:220px">
            ${btn('data-on', 'Tick all')} ${btn('data-off', 'Untick all')}
            ${btn('data-load', 'Load', 'background:#36c;border-color:#36c;color:#fff')}</span></div>
        <div style="border:1px solid #c8ccd1;border-radius:4px;padding:8px 10px;margin-bottom:10px">
          <label style="display:flex;gap:6px;align-items:flex-start"><input type="radio" name="qsrc" value="all" ${opts.source === 'all' ? 'checked' : ''} style="margin-top:3px">
            <span><b>All taxon-infobox articles without an image</b><br><span style="color:#72777d;font-size:12px">Every article using Speciesbox, Taxobox, Automatic taxobox and the like that has no picture anywhere, flagged or not. Listed in the background while cards come in; the list is kept for a week · <a href="#" data-relist>Rebuild the list now</a></span></span></label>
          <label style="display:flex;gap:6px;align-items:flex-start;margin-top:6px"><input type="radio" name="qsrc" value="body" ${opts.source === 'body' ? 'checked' : ''} style="margin-top:3px">
            <span><b>Taxon-infobox articles with a picture in the body but none in the infobox</b><br><span style="color:#72777d;font-size:12px">Moves one of the article’s own pictures into the infobox, with its caption. Wikipedia requests only (no iNaturalist), 50 articles each; uses the same weekly list.</span></span></label>
          ${sentList() ? `<label style="display:flex;gap:6px;align-items:flex-start;margin-top:6px"><input type="radio" name="qsrc" value="sent" ${opts.source === 'sent' ? 'checked' : ''} style="margin-top:3px">
            <span><b>Sent from Wikipedia mode</b><br><span style="color:#72777d;font-size:12px">${fmt(sentList().items.length)} articles from <a href="${esc(sentList().search)}" target="_blank">an iNaturalist search</a>, sent ${esc(new Date(sentList().at).toLocaleString())}. Sending another search replaces them.</span></span></label>` : ''}
          <label style="display:flex;gap:6px;align-items:flex-start;margin-top:6px"><input type="radio" name="qsrc" value="taxon" ${opts.source === 'taxon' ? 'checked' : ''} style="margin-top:3px">
            <span><b>A taxonomic group</b>, from iNaturalist’s or Wikipedia’s taxonomy: its articles without an infobox image. Choosing a group loads it.</span></label>
          <div data-txpick style="margin:4px 0 0 22px"></div>
          <label style="display:flex;gap:6px;align-items:flex-start;margin-top:6px"><input type="radio" name="qsrc" value="cats" ${opts.source === 'cats' ? 'checked' : ''} style="margin-top:3px">
            <span><b>Image requests</b> (talk pages flagged needs-image/needs-photo), chosen below</span></label></div>
        <div data-catsrc style="${opts.source !== 'cats' ? 'opacity:.45;pointer-events:none' : ''}">
        <label style="display:flex;gap:6px;align-items:flex-start;margin-bottom:8px"><input type="checkbox" data-others ${opts.others ? 'checked' : ''} style="margin-top:3px">
          <span>Also sweep the other request categories <span data-ocount style="color:#72777d"></span><br><span style="color:#72777d;font-size:12px">By place or filed by non-biology projects. Only articles with a taxon infobox are kept; the first sweep takes a while, later ones reuse saved results. Shown as the group “other request categories”.</span></span></label>
        <div data-sum style="color:#54595d;font-size:12px;margin-bottom:6px"></div>
        <div data-tr style="font-size:13px"></div>
        <div style="color:#72777d;font-size:12px;margin-top:8px">The list is kept for a day · <a href="#" data-rebuild>Refresh it now</a></div></div></div>`;
      // Choosing a group (from the search, an ancestor or a child) loads it straight away.
      taxonPicker(main.querySelector('[data-txpick]'), t => { opts.taxonSrc = t; opts.source = 'taxon'; opts.tree2 = true; saveOpts(); view = 'queue'; load(); });
      main.querySelectorAll('[name=qsrc]').forEach(r => { r.onchange = () => {
        opts.source = r.value; saveOpts();
        const cs = main.querySelector('[data-catsrc]');
        cs.style.opacity = opts.source !== 'cats' ? '.45' : ''; cs.style.pointerEvents = opts.source !== 'cats' ? 'none' : '';
      }; });
      main.querySelector('[data-relist]').onclick = e => { e.preventDefault(); qdb.putList(ALL_LIST_KEY, null).catch(err => log(err)); allData = null; e.target.textContent = 'Cleared: rebuilt at the next load'; };
      const tr = main.querySelector('[data-tr]'), sum = main.querySelector('[data-sum]');
      const tb = main.querySelector('[data-tback]');
      if (tb) tb.onclick = e => { e.preventDefault(); view = 'queue'; card = null; show(); };
      showTreeProgress();
      let t;
      try { t = await getTree(); } catch (e) { tr.innerHTML = `<div style="color:#d33">Couldn’t list the categories: ${esc(e.message || e)} · <a href="#" data-retry>Retry</a></div>`; tr.querySelector('[data-retry]').onclick = ev => { ev.preventDefault(); showTree(); }; return; }
      if (view !== 'tree') return;
      const all = Object.keys(t.info);
      main.querySelector('[data-ocount]').textContent = `(${fmt(t.others.length)})`;
      main.querySelector('[data-others]').onchange = e => { opts.others = e.target.checked; saveOpts(); };
      const subtree = c => { const out = [c]; for (const k of t.kids[c] || []) out.push(...subtree(k)); return out; };
      const draw = () => {
        const q = treeFilter.trim().toLowerCase();
        const match = c => !q || c.toLowerCase().includes(q);
        const rows = [];
        // Returns whether anything in c's subtree matches the filter; rows are added only for those.
        const go = (c, depth) => {
          const kids = t.kids[c] || [];
          const mark = rows.length;
          rows.push(null);
          let any = match(c);
          if (q || !closed.has(c)) { for (const k of kids) if (go(k, depth + 1)) any = true; }
          else if (!q) any = true;
          if (!any) { rows.length = mark; return false; }
          const i = t.info[c];
          const open = q || !closed.has(c);
          rows[mark] = `<div data-c="${esc(c)}" style="display:flex;gap:6px;align-items:center;padding:1px 0 1px ${depth * 18}px">
            <span data-tog style="width:14px;cursor:${kids.length ? 'pointer' : 'default'};color:#54595d">${kids.length ? (open ? '▾' : '▸') : ''}</span>
            <label style="display:flex;gap:6px;align-items:center;cursor:pointer"><input type="checkbox" ${excl.has(c) ? '' : 'checked'}> ${esc(depth ? catLabel(c) : c.replace(/^Category:/, ''))}</label>
            <span style="color:#72777d">${fmt(i.pages)} page${i.pages === 1 ? '' : 's'}</span>
            <a href="${esc(enUrl(c))}" target="_blank" style="font-size:11px">open</a></div>`;
          return true;
        };
        for (const r of t.roots) go(r, 0);
        tr.innerHTML = rows.join('') || '<div style="color:#72777d">No category matches the filter.</div>';
        const on = all.filter(c => !excl.has(c));
        sum.textContent = `${fmt(on.length)} of ${fmt(all.length)} categories ticked · ${fmt(on.reduce((n, c) => n + t.info[c].pages, 0))} pages in them`;
      };
      tr.onclick = e => {
        const row = e.target.closest('[data-c]');
        if (!row || !e.target.matches('[data-tog]') || !(t.kids[row.dataset.c] || []).length || treeFilter.trim()) return;
        const c = row.dataset.c;
        if (closed.has(c)) closed.delete(c); else closed.add(c);
        draw();
      };
      tr.onchange = e => {
        const row = e.target.closest('[data-c]');
        if (!row) return;
        for (const c of subtree(row.dataset.c)) if (e.target.checked) excl.delete(c); else excl.add(c);
        draw();
      };
      const f = main.querySelector('[data-f]');
      let ft = null;
      f.oninput = () => { clearTimeout(ft); ft = setTimeout(() => { treeFilter = f.value; draw(); }, 200); };
      // With a filter, the buttons act on the matching categories (and everything under them).
      const shown = () => { const q = treeFilter.trim().toLowerCase(); return q ? [...new Set(all.filter(c => c.toLowerCase().includes(q)).flatMap(subtree))] : all; };
      main.querySelector('[data-on]').onclick = () => { for (const c of shown()) excl.delete(c); draw(); };
      main.querySelector('[data-off]').onclick = () => { for (const c of shown()) excl.add(c); draw(); };
      main.querySelector('[data-load]').onclick = () => {
        if (opts.source === 'cats' && all.every(c => excl.has(c)) && !opts.others) return alert('Tick at least one category.');
        if (opts.source === 'taxon' && !opts.taxonSrc) return alert('Choose a taxonomic group first.');
        opts.excl = [...excl].filter(c => t.info[c]); opts.tree2 = true; opts.groups = {}; saveOpts();
        view = 'queue';
        load();
      };
      main.querySelector('[data-rebuild]').onclick = e => { e.preventDefault(); try { localStorage.removeItem(QTREE_KEY); } catch (err) {} treeP = null; treeData = null; showTree(); };
      draw();
    }


    // ----- review and undo: this script's edits in your contributions after a given revision -----
    // Read from Wikipedia and Wikidata themselves (not this browser's log), so edits from any browser or interface count.
    const SCRIPT_EDIT_RE = /^(Infobox images?:|Set infobox image to|Update infobox image set with|Add image \[\[:File:|Move from article body to infobox:|Moved \[\[:File:[^\]]*\]\] from the article body into the infobox)/;
    async function scriptEdits(sinceRev, sinceTime) {
      const me = (await en.get({ action: 'query', meta: 'userinfo' })).query.userinfo;
      if (me.anon || !me.name) throw new Error('Not logged in on Wikipedia.');
      const rv = sinceTime ? { timestamp: sinceTime } : (await en.get({ action: 'query', prop: 'revisions', revids: sinceRev, rvprop: 'timestamp' })).query.pages?.[0]?.revisions?.[0];
      if (!rv) throw new Error(`Revision ${sinceRev} not found.`);
      sinceRev ||= 0;
      const contribs = (site, extra) => (async () => {
        const out = [];
        let cont = {};
        while (cont) {
          const r = await site.get({ action: 'query', list: 'usercontribs', ucuser: me.name, ucend: rv.timestamp, uclimit: 'max', ucprop: 'ids|title|comment|timestamp', ...extra, ...cont });
          out.push(...r.query.usercontribs);
          cont = r.continue || null;
        }
        return out;
      })();
      const [enC, wdC] = await Promise.all([contribs(en, { ucnamespace: '0|1' }), contribs(wd, { ucnamespace: '0' }).catch(() => [])]);
      const talkFor = new Map();
      for (const c of enC) {
        const m = c.ns === 1 && /^Article now has an image \(\[\[Special:Diff\/(\d+)\]\]\)/.exec(c.comment || '');
        if (m) talkFor.set(+m[1], c.revid);
      }
      const wdByObs = new Map();
      for (const c of wdC) {
        const m = /Image from iNaturalist observation (\d+)/.exec(c.comment || '');
        if (m) wdByObs.set(m[1], c.title);
      }
      return enC.filter(c => c.ns === 0 && c.revid >= sinceRev && SCRIPT_EDIT_RE.test(c.comment || '')).sort((x, y) => x.revid - y.revid).map(c => {
        const files = [...(c.comment || '').matchAll(/\[\[:File:([^\]]+)\]\]/g)].map(m => m[1]);
        const om = /iNaturalist observations? ([\d, ]+)/.exec(c.comment || '');
        const obsIds = om ? om[1].split(/[, ]+/).filter(Boolean) : [];
        const iface = (/\((cat queue|Wiki dialog|iNat dialog|Commons button|Commons editor) interface\b/.exec(c.comment || '') || [])[1] || '';
        return { article: c.title, revid: c.revid, timestamp: c.timestamp, files, obsIds, obsId: obsIds[0] || '', iface,
          talkRevid: talkFor.get(c.revid) || null, wdItems: [...new Set(obsIds.map(o => wdByObs.get(o)).filter(Boolean))] };
      });
    }
    async function undoScriptEdit(e) {
      const done = [];
      const token = await en.token();
      await en.post({ action: 'edit', title: e.article, undo: e.revid, token, assert: 'user', summary: `Undo: ${e.files.map(f => `[[:File:${f}]]`).join(', ')} (wrong or unchecked taxon)`, _case: 'WP-UNDO' });
      artCache.delete(e.article);
      done.push('article edit undone');
      if (e.talkRevid) {
        try { await en.post({ action: 'edit', title: 'Talk:' + e.article, undo: e.talkRevid, token: await en.token(), assert: 'user', summary: 'Undo: restore photo request (image change undone)', _case: 'WP-TALK-UNDO' }); done.push('talk-page request restored'); }
        catch (err) { done.push(`talk page not restored (${err.message || err})`); }
      }
      for (const q of e.wdItems) {
        try {
          for (const prop of ['P18', 'P10']) {
            const claims = (await wd.get({ action: 'wbgetclaims', entity: q, property: prop })).claims?.[prop] || [];
            for (const c of claims) {
              if (!e.files.includes(c.mainsnak?.datavalue?.value)) continue;
              await wd.post({ action: 'wbremoveclaims', claim: c.id, token: await wd.token(), assert: 'user', summary: 'Undo: image added from iNaturalist', _case: 'WD-UNDO' });
              done.push(`Wikidata image removed from ${q}`);
            }
          }
        } catch (err) { done.push(`Wikidata ${q} not changed (${err.message || err})`); }
      }
      for (const x of activity.all()) if (x.revid === e.revid) activity.update(x.id, { undone: true });
      return done.join('; ') + '.';
    }
    async function checkEntryTaxon(e) {
      if (!e.obsId) return { s: '?', msg: 'no observation in the edit summary' };
      const o = (await inatGet(`https://api.inaturalist.org/v1/observations/${e.obsId}`)).results?.[0];
      if (!o?.taxon) return { s: '?', msg: 'observation not found' };
      const art = await loadArticle(e.article);
      if (art.missing) return { s: '?', msg: `observation is ${esc(o.taxon.name)}; article missing` };
      const tx = await resolveArticleTaxon(art, art.title);
      if (!tx.inatId) return { s: '?', msg: `observation is <i>${esc(o.taxon.name)}</i>; no iNaturalist taxon matches the article’s infobox` };
      const ok = String(o.taxon.id) === String(tx.inatId) || (o.taxon.ancestor_ids || []).map(String).includes(String(tx.inatId));
      return ok && (tx.taxon?.rank_level ?? 99) <= 10
        ? { s: 'ok', msg: `same taxon (<i>${esc(o.taxon.name)}</i>)` }
        : { s: 'bad', msg: `observation is <i>${esc(o.taxon.name)}</i>; the article’s taxon is <i>${esc(tx.taxon?.name || tx.name || '?')}</i>${tx.taxon && tx.taxon.rank_level > 10 ? ` (${esc(tx.taxon.rank)})` : ''}` };
    }
    // Checks in rounds of 25 edits (observations, articles, Wikidata and iNaturalist taxa fetched together for each
    // round), so rows fill in as each round finishes. onStage reports what's being fetched.
    async function checkAllTaxa(list, onResult, onStage = () => {}) {
      const taxa = new Map();
      for (let k = 0; k < list.length; k += 25) {
        const part = list.slice(k, k + 25), where = `edits ${k + 1}–${k + part.length} of ${list.length}`;
        const obs = new Map(), arts = new Map(), wdInat = new Map();
        const obsIds = [...new Set(part.map(e => e.obsId).filter(Boolean))];
        onStage(`${where}: observations…`);
        if (obsIds.length) {
          const r = await inatGet(`https://api.inaturalist.org/v1/observations?id=${obsIds.join(',')}&per_page=100`, 'high');
          for (const o of r.results || []) obs.set(String(o.id), o);
        }
        onStage(`${where}: articles…`);
        for (const [t, p] of await fetchPages([...new Set(part.map(e => e.article))])) arts.set(t, p);
        const qids = [...new Set([...arts.values()].map(p => p.qid).filter(Boolean))];
        if (qids.length) {
          onStage(`${where}: Wikidata…`);
          const r = await wd.get({ action: 'wbgetentities', ids: qids.join('|'), props: 'claims' });
          for (const q of qids) {
            const vs = (r.entities?.[q]?.claims?.P3151 || []).map(x => x.mainsnak?.datavalue?.value).filter(Boolean).map(String);
            if (vs.length) wdInat.set(q, vs);
          }
        }
        const tids = [...new Set([...arts.values()].flatMap(p => (p.qid && wdInat.get(p.qid)) || []).filter(t => !taxa.has(t)))];
        if (tids.length) {
          onStage(`${where}: iNaturalist taxa…`);
          const r = await inatGet(`https://api.inaturalist.org/v1/taxa/${tids.join(',')}`, 'high');
          for (const t of r.results || []) taxa.set(String(t.id), t);
        }
        for (const [j, e] of part.entries()) {
          let res;
          try {
            const o = obs.get(String(e.obsId)), p = arts.get(e.article);
            if (!e.obsId) res = { s: '?', msg: 'no observation in the edit summary' };
            else if (!o?.taxon) res = { s: '?', msg: 'observation not found' };
            else if (!p) res = { s: '?', msg: `observation is <i>${esc(o.taxon.name)}</i>; article missing` };
            else if (isHybridTaxon(o.taxon) !== articleIsHybrid(p)) res = { s: 'bad', msg: `observation is <i>${esc(o.taxon.name)}</i> (${isHybridTaxon(o.taxon) ? 'a hybrid' : 'not a hybrid'}); the article is ${articleIsHybrid(p) ? '' : 'not '}about a hybrid` };
            else if (aboutPartOfTaxon(p.text)) res = { s: 'bad', msg: `the article is about a population or form (“${esc(aboutPartOfTaxon(p.text))}”), not the whole taxon (observation is <i>${esc(o.taxon.name)}</i>)` };
            else {
              let tids = p.qid ? wdInat.get(p.qid) || [] : [];
              if (!tids.length) {      // no iNaturalist ID on Wikidata: the article dialog's name rules
                onStage(`${where}: matching ${e.article} by name…`);
                const r = await resolveArticleTaxon({ ...p, missing: false }, p.title);
                if (r.inatId) { tids = [String(r.inatId)]; if (r.taxon) taxa.set(String(r.inatId), r.taxon); }
              }
              if (!tids.length) res = { s: '?', msg: `observation is <i>${esc(o.taxon.name)}</i>; no iNaturalist taxon matches the article’s infobox` };
              else {
                // Matches if the observation is the article's taxon or below it — counting a taxon iNaturalist has
                // replaced (Wikidata still holding the old ID) as its replacement.
                const obsLine = [String(o.taxon.id), ...(o.taxon.ancestor_ids || []).map(String)];
                const hit = tids.find(t => obsLine.includes(t) || (taxa.get(t)?.current_synonymous_taxon_ids || []).map(String).some(x => obsLine.includes(x)
                  && sameEpithet(taxa.get(t).name, o.taxon.name)));
                const tx = taxa.get(hit || tids[0]);
                const replaced = hit && !obsLine.includes(hit);
                res = hit && (tx?.rank_level ?? 99) <= 10
                  ? { s: 'ok', msg: `same taxon (<i>${esc(o.taxon.name)}</i>)${replaced ? '; Wikidata has iNaturalist’s older ID for it' : ''}` }
                  : { s: 'bad', msg: `observation is <i>${esc(o.taxon.name)}</i>; the article’s taxon is <i>${esc(tx?.name || tids[0])}</i>${tx && tx.rank_level > 10 ? ` (${esc(tx.rank)})` : ''}` };
              }
            }
          } catch (err) { res = { s: '?', msg: esc(err.message || err) }; }
          onResult(k + j, res);
        }
      }
      onStage('');
    }
    // ----- fill missing captions: your photo edits whose infobox image still has no caption -----
    // The list of captions to fill: kept while you're elsewhere in the queue, and saved in this browser so a reload
    // restores it with your edits and ticks. Saves still waiting their turn when the page closed go back to unsaved.
    const CAP_KEY = 'inatInfobox.captionList';
    let capState = (() => { const v = lsGet(CAP_KEY, null); if (v) { v.busy = false; for (const r of v.rows || []) if (r.st === 'waiting') r.st = ''; } return v; })();
    const saveCap = () => lsSet(CAP_KEY, capState);
    const capOut = () => view === 'caps' ? main.querySelector('[data-cout]') : null;
    async function showCaptions() {
      view = 'caps'; card = null;
      renderSide();
      const since = capState?.since || new Date(Date.now() - 30 * 864e5).toISOString().slice(0, 10);
      main.innerHTML = `<div style="${box};padding:14px 16px">
        <div style="display:flex;justify-content:space-between;align-items:center;gap:8px;flex-wrap:wrap"><b>Fill missing captions</b>
          <a href="#" data-cback>← Back to the queue</a></div>
        <div style="color:#54595d;font-size:12px;margin:6px 0">Your edits made with this script that added an iNaturalist photo, where the infobox still shows that photo with no caption. Captions are built as on queue cards (place, annotations, host). Edit any before saving; untick to leave one out. The list stays while you're in the queue and after a reload; Find builds a new one.</div>
        <label>Edits since <input type="date" data-csince value="${since}"></label> ${btn('data-cfind', 'Find')}
        <div data-cout style="margin-top:10px"></div></div>`;
      main.querySelector('[data-cback]').onclick = e => { e.preventDefault(); view = 'queue'; show(); };
      main.querySelector('[data-cfind]').onclick = () => { if (!capState?.busy) findMissingCaptions(main.querySelector('[data-csince]').value); };
      renderCaps();
    }
    const capStatus = r => r.st === 'waiting' ? 'waiting…' : r.st?.startsWith('saved:') ? `<a href="https://en.wikipedia.org/w/index.php?diff=${esc(r.st.slice(6))}" target="_blank">saved</a>`
      : r.st?.startsWith('err:') ? `<span style="color:#d33">${esc(r.st.slice(4))}</span>` : esc(r.st || '');
    function renderCaps() {
      const out = capOut();
      if (!out) return;
      const cs = capState;
      if (!cs) { out.innerHTML = ''; return; }
      if (cs.busy || !cs.rows?.length) { out.innerHTML = `<div style="color:#54595d">${cs.msg || ''}</div>`; return; }
      const left = cs.rows.filter(r => !r.st?.startsWith('saved:')).length;
      out.innerHTML = `<div style="font-size:12px;color:#54595d;margin-bottom:6px">${cs.rows.length} of ${cs.total} uncaptioned photo${cs.total === 1 ? '' : 's'} ${cs.rows.length === 1 ? 'has' : 'have'} a caption to offer (edits since ${esc(cs.since)}) · ${left} not saved yet · <a href="#" data-cclear>clear the list</a></div>
          <table style="width:100%;border-collapse:collapse;font-size:13px">${cs.rows.map((r, i) => `<tr style="border-top:1px solid #eaecf0">
            <td style="padding:4px"><input type="checkbox" data-crow="${i}" ${r.on ? 'checked' : ''} ${r.st?.startsWith('saved:') ? 'disabled' : ''}></td>
            <td style="padding:4px"><a href="${esc(enUrl(r.article))}" target="_blank">${esc(r.article)}</a>${r.slot === 'image2' ? ' (image2)' : ''}<div style="font-size:11px;color:#72777d">${esc(r.file)} · <a href="https://www.inaturalist.org/observations/${esc(r.obsId)}" target="_blank">obs. ${esc(r.obsId)}</a></div></td>
            <td style="padding:4px;width:55%"><input data-ccap="${i}" value="${esc(r.caption)}" style="width:100%;box-sizing:border-box;padding:4px;font:12px monospace;border:1px solid #a2a9b1;border-radius:2px"></td>
            <td style="padding:4px;font-size:12px" data-cst="${i}">${capStatus(r)}</td></tr>`).join('')}</table>
          <div style="margin-top:10px">${btn('data-csave', 'Save ticked captions', 'background:#36c;border-color:#36c;color:#fff')}</div>`;
      out.querySelector('[data-cclear]').onclick = e => { e.preventDefault(); if (cs.rows.some(r => r.st === 'waiting')) return; capState = null; lsSet(CAP_KEY, null); renderCaps(); };
      out.querySelectorAll('[data-crow]').forEach(cb => { cb.onchange = () => { cs.rows[+cb.dataset.crow].on = cb.checked; saveCap(); }; });
      out.querySelectorAll('[data-ccap]').forEach(inp => { inp.oninput = () => { cs.rows[+inp.dataset.ccap].caption = inp.value; saveCap(); }; });
      out.querySelector('[data-csave]').onclick = () => {
        cs.rows.forEach((r, i) => {
          if (!r.on || r.st === 'waiting' || r.st?.startsWith('saved:')) return;
          const set = st => { r.st = st; if (capState === cs) saveCap(); const el = capState === cs && capOut()?.querySelector(`[data-cst="${i}"]`); if (el) el.innerHTML = capStatus(r); };
          const caption = r.caption.trim();
          if (!caption) return set('empty, skipped');
          set('waiting');
          paced(async () => {
            try {
              const art = await loadArticle(r.article);
              const it = readSlots(art.text, TAXO_LAYOUT)[r.slot];
              if (!it?.file || normFile(it.file) !== normFile(r.file)) return set('image changed since; skipped');
              if (it.caption) return set('has a caption now; skipped');
              const edit = await saveArticle(art, writeSlot(art.text, r.slot, { ...it, caption, orig: r.slot, replaced: false }, TAXO_LAYOUT),
                `Infobox ${r.slot === 'image2' ? 'image2 ' : ''}caption from iNaturalist observation ${r.obsId}`, 'WP-CAPTION');
              set('saved:' + edit.newrevid);
            } catch (e) { set('err:' + (e.message || e)); }
          });
        });
      };
    }
    // Keeps running if you go back to the queue; the result is shown when you return.
    async function findMissingCaptions(sinceDate) {
      const cs = capState = { since: sinceDate, rows: [], total: 0, busy: true, msg: '' };
      const say = t => { cs.msg = t; if (capState === cs) renderCaps(); };
      try {
        say('Reading your contributions…');
        const edits = (await scriptEdits(null, new Date(sinceDate + 'T00:00:00').toISOString())).filter(e => e.files.length && e.obsIds.length);
        const latest = new Map();
        for (const e of edits) latest.set(e.article, e);
        const arts = [...latest.keys()];
        const rows = [];
        for (let k = 0; k < arts.length; k += 50) {
          say(`Reading articles… ${Math.min(k + 50, arts.length)} of ${arts.length}`);
          const pages = await fetchPages(arts.slice(k, k + 50));
          for (const t of arts.slice(k, k + 50)) {
            const p = pages.get(t), e = latest.get(t);
            if (!p || !findInfobox(p.text)) continue;
            const cur = readSlots(p.text, TAXO_LAYOUT);
            for (const slot of ['image', 'image2']) {
              const it = cur[slot];
              if (!it?.file || it.caption) continue;
              const fi = e.files.findIndex(f => normFile(f) === normFile(it.file));
              if (fi < 0) continue;
              // Which observation: the only one, else the one whose number is in the file name, else by position.
              const obsId = e.obsIds.length === 1 ? e.obsIds[0] : e.obsIds.find(o => it.file.includes(o)) || e.obsIds[fi] || '';
              if (obsId) rows.push({ article: p.title, slot, file: it.file, obsId, caption: '' });
            }
          }
        }
        if (!rows.length) { cs.busy = false; say(`No uncaptioned photos among ${arts.length} article${arts.length === 1 ? '' : 's'} you edited since ${esc(sinceDate)}.`); return; }
        const ids = [...new Set(rows.map(r => r.obsId))], obs = new Map();
        for (let k = 0; k < ids.length; k += 100) {
          say(`Reading observations on iNaturalist… ${Math.min(k + 100, ids.length)} of ${ids.length}`);
          const r = await request('GET', `https://api.inaturalist.org/v1/observations?id=${ids.slice(k, k + 100).join(',')}&per_page=100`, { priority: 'high' });
          for (const o of r.results || []) obs.set(String(o.id), trimObs(o));
        }
        let n = 0;
        for (const r of rows) {
          say(`Building captions… ${++n} of ${rows.length}`);
          const o = obs.get(String(r.obsId));
          if (!o) continue;
          const pl = await placeText(o, 'high').catch(() => '');
          r.caption = buildCaption(o, o.taxon, pl, null);
        }
        Object.assign(cs, { rows: rows.filter(r => r.caption).map(r => ({ ...r, on: true, st: '' })), total: rows.length, busy: false, msg: '' });
        if (!cs.rows.length) cs.msg = `None of the ${rows.length} uncaptioned photo${rows.length === 1 ? '' : 's'} has a caption to offer.`;
        if (capState === cs) { saveCap(); renderCaps(); }
      } catch (e) { cs.busy = false; say(`<span style="color:#d33">${esc(e.message || e)}</span>`); }
    }
    async function showUndo() {
      view = 'undo'; card = null;
      side.innerHTML = `<div><a href="#" data-back>← Back</a></div>
        <div style="color:#54595d">Lists this script’s infobox edits in your Wikipedia contributions from a revision ID onward (that revision included), from any browser or interface, and checks each one: does the observation’s taxon match the article’s? Undo reverts the article edit, restores the talk-page photo request and removes the matching Wikidata image. Commons uploads stay.</div>`;
      side.querySelector('[data-back]').onclick = e => { e.preventDefault(); view = opts.tree2 ? 'queue' : 'tree'; card = null; show(); };
      main.innerHTML = `<div style="${box};padding:14px 16px">
        <div style="margin-bottom:10px">${btn('data-auto', 'Undo all mismatches from the past two hours', 'color:#d33')}
          <div style="font-size:12px;color:#54595d;margin-top:3px">Edits with an interface note in the summary, checked against iNaturalist; every ✗ is undone (article, talk page, Wikidata) without asking. ? rows are left for you.</div></div>
        <label>Edits from revision ID <input data-since value="${esc(opts.undoSince || '')}" placeholder="1389153068" style="width:130px;padding:3px"></label> ${btn('data-list', 'List')}
        <div data-ul style="margin-top:10px"></div></div>`;
      const ul = main.querySelector('[data-ul]');
      main.querySelector('[data-auto]').onclick = async ev => {
        ev.target.disabled = true;
        ul.innerHTML = 'Reading your contributions from the past two hours…';
        let list;
        try { list = (await scriptEdits(0, new Date(Date.now() - 2 * 3600e3).toISOString())).filter(e => e.iface); }
        catch (err) { ul.innerHTML = `<span style="color:#d33">${esc(err.message || err)}</span>`; ev.target.disabled = false; return; }
        if (!list.length) { ul.innerHTML = 'No edits with an interface note in your contributions from the past two hours.'; ev.target.disabled = false; return; }
        await runList(list, true);
        ev.target.disabled = false;
      };
      main.querySelector('[data-list]').onclick = async () => {
        const n = parseInt(main.querySelector('[data-since]').value.replace(/\D/g, ''), 10) || 0;
        if (!n) { ul.innerHTML = '<span style="color:#d33">Enter a revision ID.</span>'; return; }
        opts.undoSince = n; saveOpts();
        ul.innerHTML = 'Reading your contributions…';
        let list;
        try { list = await scriptEdits(n); } catch (err) { ul.innerHTML = `<span style="color:#d33">${esc(err.message || err)}</span>`; return; }
        if (!list.length) { ul.innerHTML = 'No infobox edits by this script in your contributions from that revision on.'; return; }
        runList(list, false);
      };
      // The table, its checks, and undo. auto: once the checks finish, undo every ✗ (mismatch) without asking.
      async function runList(list, auto) {
        ul.innerHTML = `<div style="display:flex;gap:10px;align-items:center;margin-bottom:6px;flex-wrap:wrap"><b>${fmt(list.length)} edits</b> <span data-tally style="color:#54595d">checking…</span> ·
            <a href="#" data-all>select all</a> · <a href="#" data-bad>select mismatches only</a> · <a href="#" data-none>select none</a>
            <span style="flex:1"></span>${btn('data-undo', 'Undo selected', 'color:#d33')}</div>
          <table style="width:100%;border-collapse:collapse;font-size:13px">${list.map((e, i) => `<tr style="border-top:1px solid #eaecf0">
            <td style="padding:4px;vertical-align:top"><input type="checkbox" data-u="${i}" checked></td>
            <td style="padding:4px"><a href="${esc(enUrl(e.article))}" target="_blank">${esc(e.article)}</a><div style="color:#72777d;font-size:11px"><a href="https://en.wikipedia.org/w/index.php?diff=${e.revid}" target="_blank">diff ${e.revid}</a>${e.iface ? ` · ${esc(e.iface)}` : ''}${e.obsId ? ` · <a href="https://www.inaturalist.org/observations/${e.obsId}" target="_blank">observation ${e.obsId}</a>` : ''}${e.talkRevid ? ' · talk page' : ''}${e.wdItems.length ? ` · Wikidata ${e.wdItems.join(', ')}` : ''}</div></td>
            <td style="padding:4px" data-st="${i}"><span style="color:#72777d">checking…</span></td></tr>`).join('')}</table>`;
        const res = [];
        const sel = f => ul.querySelectorAll('[data-u]').forEach(cb => { cb.checked = f(+cb.dataset.u); });
        ul.querySelector('[data-all]').onclick = ev => { ev.preventDefault(); sel(() => true); };
        ul.querySelector('[data-none]').onclick = ev => { ev.preventDefault(); sel(() => false); };
        ul.querySelector('[data-bad]').onclick = ev => { ev.preventDefault(); sel(i => res[i] && res[i].s !== 'ok'); };
        const tally = ul.querySelector('[data-tally]');
        let stage = '';
        const count = () => { const c = { ok: 0, bad: 0, '?': 0 }; res.forEach(r => r && c[r.s]++); tally.textContent = `checked ${res.filter(Boolean).length} of ${list.length}: ${c.ok} ✓ · ${c.bad} ✗ · ${c['?']} ?${stage ? ` — fetching ${stage}` : ''}`; };
        if (auto) sel(() => false);
        const checks = checkAllTaxa(list, (i, r) => {
          res[i] = r;
          count();
          if (auto && r.s === 'bad') { const cb = ul.querySelector(`[data-u="${i}"]`); if (cb) cb.checked = true; }
          const cell = ul.querySelector(`[data-st="${i}"]`);
          if (cell?.isConnected && !cell.dataset.busy) cell.innerHTML = `<span style="color:${r.s === 'ok' ? '#14866d' : r.s === 'bad' ? '#d33' : '#ac6600'}">${r.s === 'ok' ? '✓' : r.s === 'bad' ? '✗' : '?'} ${r.msg}</span>`;
        }, st => { stage = st; count(); }).catch(err => { tally.textContent = `Checks stopped: ${err.message || err}`; throw err; });
        const undoBtn = ul.querySelector('[data-undo]');
        const undoPicked = async (picked, btnEl) => {
          btnEl.disabled = true;
          for (const [k, [e, i]] of picked.entries()) {
            const cell = ul.querySelector(`[data-st="${i}"]`);
            cell.dataset.busy = '1';
            cell.innerHTML = `<span style="color:#36c">undoing… (${k + 1} of ${picked.length})</span>`;
            try {
              const m = await undoScriptEdit(e);
              cell.innerHTML = `<span style="color:#14866d">Undone: ${esc(m)}</span>`;
              delete done[e.article]; lsSet(QDONE, done);
            } catch (err) { cell.innerHTML = `<span style="color:#d33">Undo failed: ${esc(err.message || err)} · <a href="https://en.wikipedia.org/w/index.php?title=${encodeURIComponent(e.article)}&action=history" target="_blank">history</a></span>`; }
            if (k < picked.length - 1) await sleep(CONFIG.queueSaveGapSec * 1000);
          }
          btnEl.disabled = false;
        };
        undoBtn.onclick = async () => {
          const picked = list.map((e, i) => [e, i]).filter(([, i]) => ul.querySelector(`[data-u="${i}"]`)?.checked);
          if (!picked.length || !confirm(`Undo ${picked.length} edit${picked.length > 1 ? 's' : ''} on Wikipedia (and their talk-page and Wikidata changes)?`)) return;
          await undoPicked(picked, undoBtn);
        };
        if (auto) {
          try { await checks; } catch (err) { return; }
          const picked = list.map((e, i) => [e, i]).filter(([, i]) => res[i]?.s === 'bad');
          tally.textContent += picked.length ? ` — undoing the ${picked.length} mismatch${picked.length > 1 ? 'es' : ''}…` : ' — no mismatches to undo.';
          if (picked.length) await undoPicked(picked, undoBtn);
          if (picked.length) tally.textContent = tally.textContent.replace(/ — undoing.*$/, ` — undid ${picked.length} mismatch${picked.length > 1 ? 'es' : ''} (see each row).`);
        }
      }
      if (opts.undoSince) main.querySelector('[data-since]').value = opts.undoSince;
    }

    // ----- the card -----
    async function show() {
      if (view === 'undo') return showUndo();
      if (view === 'caps') return showCaptions();
      if (view === 'tree') return showTree();
      renderSide();
      const vis = visible();
      if (!vis.length) { card = null; waiting(); return; }
      // A card brought back with Previous stays in front until you act on it.
      const item = card?.pinned && vis.some(x => x.title === card.item.title) ? vis.find(x => x.title === card.item.title) : vis[0];
      prefetch();
      if (card?.item.title !== item.title) {
        card = { item, prep: null, main: 0, second: null, cap1: '', cap2: '', edited1: false, edited2: false };
        main.innerHTML = `<div style="${box};padding:16px">Loading <b>${esc(item.title)}</b>…<div data-lstage style="margin-top:6px;font-size:12px;color:#54595d"></div></div>`;
      }
      const c = card;
      // While it loads, say what it is waiting for (and how busy iNaturalist's line is), with a way out.
      const t0 = Date.now();
      const tick = setInterval(() => {
        const el = card === c && !c.prep && main.querySelector('[data-lstage]');
        if (!el) return clearInterval(tick);
        const q = inatQueueInfo(), secs = Math.round((Date.now() - t0) / 1000);
        el.innerHTML = `${esc(prepStage.get(item.title) || 'starting')} · ${secs} s`
          + (/iNaturalist/.test(prepStage.get(item.title) || '') ? ` · iNaturalist: ${q.inFlight} request${q.inFlight === 1 ? '' : 's'} in progress, ${q.waiting} waiting` : '')
          + (inatPausedUntil > Date.now() ? ` · iNaturalist rate limit: resuming in ${Math.ceil((inatPausedUntil - Date.now()) / 1000)} s` : '')
          + (secs >= 10 ? ` · <a href="#" data-lskip>Skip for now</a>` : '');
        const sk = el.querySelector('[data-lskip]');
        if (sk) sk.onclick = e => { e.preventDefault(); clearInterval(tick); skip(); };
      }, 1000);
      const prep = await prepare(item, 'high');
      clearInterval(tick);
      if (card !== c) return;
      if (prep.drop) {
        autoNotes.push(`${item.title} (${prep.drop})`);
        if (prep.mark) { done[item.title] = prep.mark; lsSet(QDONE, done); } else skipped.add(item.title);
        card = null;
        return show();
      }
      if (!prep.error && prep.cands?.length && prep.cands.every(isKill) && !item.killerDeferred) {
        item.killerDeferred = true;
        items.push(...items.splice(items.indexOf(item), 1));
        autoNotes.push(`${item.title} (moved to the end: only photos from tagged observers)`);
        card = null;
        return show();
      }
      if (prep.error) {
        main.innerHTML = `<div style="${box};padding:16px"><b>${esc(item.title)}</b>: <span style="color:#d33">${esc(prep.error)}</span><div style="margin-top:8px">${btn('data-retry', 'Retry')} ${btn('data-skip', 'Skip')}</div></div>`;
        main.querySelector('[data-retry]').onclick = () => { preps.delete(item.title); show(); };
        main.querySelector('[data-skip]').onclick = skip;
        return;
      }
      c.prep = prep;
      if (prep.body) { if (c.cap1 === '' && !c.edited1) c.cap1 = prep.files[c.main]?.caption || ''; renderBodyCard(); return; }
      renderCard();
      fillCaption(1);
    }
    // ----- body-image cards: move one of the article's own pictures into its empty infobox -----
    const fileUrl = (f, w) => `https://en.wikipedia.org/wiki/Special:FilePath/${encodeURIComponent(f.replace(/ /g, '_'))}?width=${w}`;
    function renderBodyCard() {
      const { item, prep } = card;
      const sel = prep.files[card.main];
      main.innerHTML = `<div style="${box};padding:14px 16px;display:flex;flex-direction:column;gap:10px">
        <div style="display:flex;justify-content:space-between;align-items:baseline;gap:8px;flex-wrap:wrap">
          <div><a href="${esc(enUrl(prep.art.title))}" target="_blank" style="font-size:18px;font-weight:bold">${esc(prep.art.title)}</a>
            <span style="color:#54595d">· ${prep.files.length} picture${prep.files.length === 1 ? '' : 's'} in the article body, infobox empty</span></div>
          <span style="font-size:12px;padding:2px 8px;border-radius:3px;background:#eaf3ff;color:#36c">Move into the infobox</span></div>
        <div style="height:420px;border-radius:3px;background:#eaecf0 url(&quot;${esc(fileUrl(sel.file, 800))}&quot;) center/contain no-repeat"></div>
        <div style="font-size:12px;color:#54595d"><a href="https://en.wikipedia.org/wiki/File:${esc(encodeURIComponent(sel.file.replace(/ /g, '_')))}" target="_blank">File:${esc(sel.file)}</a>${BODY_MAP_RE.test(sel.file) ? ' · <b>looks like a map or diagram</b>' : ''} · body caption: ${sel.caption ? esc(sel.caption) : '<i>none</i>'}</div>
        <div style="display:flex;gap:6px;flex-wrap:wrap">${prep.files.map((f, i) => `<div style="position:relative">
          <img data-bpick="${i}" src="${esc(fileUrl(f.file, 120))}" title="${esc(f.file)}" style="width:64px;height:64px;object-fit:cover;border-radius:3px;cursor:pointer;border:3px solid ${i === card.main ? '#36c' : 'transparent'};${BODY_MAP_RE.test(f.file) ? 'opacity:.6' : ''}">
          ${i < 9 ? `<span style="position:absolute;left:3px;top:2px;font:bold 10px sans-serif;color:#fff;text-shadow:0 0 3px #000">${i + 1}</span>` : ''}</div>`).join('')}</div>
        <label style="font-size:12px;color:#54595d">Caption in the infobox (from the body; edit freely)
          <input data-cap1 value="${esc(card.cap1)}" placeholder="No caption" style="display:block;width:100%;box-sizing:border-box;padding:5px;border:1px solid #a2a9b1;border-radius:2px;font:13px monospace;margin-top:2px"></label>
        <div style="display:flex;gap:8px;justify-content:space-between;align-items:center;border-top:1px solid #eaecf0;padding-top:10px">
          <div style="font-size:12px;color:#54595d">The picture is removed from the body and becomes the infobox image. Up next: ${visible().slice(1, 5).map(x => esc(x.title)).join(' · ') || '—'}</div>
          <div style="display:flex;gap:8px;flex:none">${hist.length ? btn('data-pv', '← <span style="color:#72777d">B</span>') : ''}${btn('data-sk', 'Skip <span style="color:#72777d">S</span>')}${btn('data-rj', 'Reject <span style="color:#72777d">R</span>', 'color:#d33')}${btn('data-ok', '✓ Move <span style="opacity:.75">A</span>', 'background:#36c;border-color:#36c;color:#fff')}</div>
        </div></div>`;
      main.querySelectorAll('[data-bpick]').forEach(el => { el.onclick = () => bodyPick(+el.dataset.bpick); });
      const c1 = main.querySelector('[data-cap1]');
      c1.oninput = () => { card.cap1 = c1.value; card.edited1 = true; };
      main.querySelector('[data-sk]').onclick = skip;
      main.querySelector('[data-rj]').onclick = reject;
      main.querySelector('[data-ok]').onclick = bodyApprove;
      main.querySelector('[data-pv]')?.addEventListener('click', previous);
    }
    function bodyPick(i) {
      if (!card?.prep?.body || i < 0 || i >= card.prep.files.length) return;
      card.main = i; card.edited1 = false; card.cap1 = card.prep.files[i].caption || '';
      renderBodyCard();
    }
    function bodyApprove() {
      const c = card;
      if (!c?.prep?.body) return;
      const f = c.prep.files[c.main], caption = c.cap1;
      skipped.add(c.item.title);
      const job = { cancelled: false, started: false };
      remember('approve', c, job);
      paced(() => bodyMoveJob(c.item, f.file, caption), job);
      advance();
    }
    async function bodyMoveJob(item, file, caption) {
      const toast = jobToast(`${item.title} · move into infobox`, fileUrl(file, 120));
      const entry = { kind: 'queue-body', file, uploaded: false };
      try {
        const art = await loadArticle(item.title);
        const info = getInfoboxImage(art.text);
        if (!info || info.kind !== 'none' || info.image2) throw new Error('the infobox has an image now');
        const hit = findBodyFile(art.text, [file]);
        if (!hit) throw new Error(`File:${file} is no longer in the article body`);
        const out = writeSlot(removeBodyFile(art.text, hit), 'image', { file: hit.file, caption, orig: null, replaced: true }, TAXO_LAYOUT);
        const edit = await saveArticle(art, out, `Moved [[:File:${hit.file}]] from the article body into the infobox`, 'WP-IB-MOVE');
        Object.assign(entry, { revid: edit.newrevid, article: art.title, action: 'moved a body image into the infobox' });
        activity.add(entry);
        done[item.title] = 'approved'; lsSet(QDONE, done);
        toast.done(`Saved — <a href="https://en.wikipedia.org/w/index.php?diff=${edit.newrevid}" target="_blank">diff</a>`, true);
      } catch (e) {
        skipped.delete(item.title);
        toast.done(`<span style="color:#d33">${esc(e.message || e)}</span>`, false);
      }
    }

    // Candidates are iNaturalist photos ({ obs, photo }) or Commons files ({ commons: true, file, thumb, width, height }).
    const cFileUrl = f => `https://commons.wikimedia.org/wiki/File:${encodeURIComponent(f.replace(/ /g, '_'))}`;
    const cSmall = x => x.commons ? x.thumb : x.photo.url;
    const cMedium = x => x.commons ? x.thumb : x.photo.url.replace('/square.', '/medium.');
    const cLarge = x => x.commons ? commonsThumb(x.file, 1600) : x.photo.url.replace('/square.', '/large.');
    const cLink = x => x.commons ? cFileUrl(x.file) : `https://www.inaturalist.org/photos/${x.photo.id}`;
    function renderCard() {
      const { item, prep } = card;
      const sel = prep.cands[card.main], sel2 = card.second != null ? prep.cands[card.second] : null;
      const meta = x => x.commons ? `<b>already on Commons</b> · ${x.width}×${x.height} · <a href="${esc(cFileUrl(x.file))}" target="_blank">File:${esc(x.file)}</a> · no upload needed`
        + (x.twinObs ? ` · same picture as <a href="https://www.inaturalist.org/observations/${x.twinObs.id}" target="_blank">iNaturalist observation ${x.twinObs.id}</a> by ${esc(decodeEntities(x.twinObs.user?.name || x.twinObs.user?.login || '?'))} (its copy is no larger; {{iNaturalist}} is added to the file page if missing)` : '')
        : (x.twin ? `<b>same picture as <a href="${esc(cFileUrl(x.twin.file))}" target="_blank">File:${esc(x.twin.file)}</a> (${x.twin.width}×${x.twin.height})</b>: the larger iNaturalist original goes over it as a new version · ` : '') + `${esc(x.photo.license_code)}${photoDims(x.photo) ? ' · ' + photoDims(x.photo) : ''}${x.obs.faves_count ? ` · ★${x.obs.faves_count}` : ''}`
        + ` · <a href="https://www.inaturalist.org/observations/${x.obs.id}" target="_blank">observation ${x.obs.id}</a> by ${esc(decodeEntities(x.obs.user?.name || x.obs.user?.login || '?'))}${usedObservers.count(x.obs.user) ? ` (used ${usedObservers.count(x.obs.user)}× before)` : ''}${x.obs.quality_grade && x.obs.quality_grade !== 'research' ? ` · <b style="color:#ac6600">${x.obs.quality_grade === 'needs_id' ? 'Needs ID' : 'Casual'} observation</b>` : ''}`
        + `${x.obs.observed_on ? ' · ' + esc(x.obs.observed_on) : ''}${x.obs.place_guess ? ' · ' + esc(x.obs.place_guess) : ''}${x.obs.quality_grade !== 'research' ? ` · <b>${esc(x.obs.quality_grade)}</b>` : ''}`;
      const big = cLarge;
      const wdOk = prep.tx.via === 'wikidata' && String(prep.tx.inatId) === String(item.inat);
      main.innerHTML = `<div style="${box};padding:14px 16px;display:flex;flex-direction:column;gap:12px">
        <div style="display:flex;justify-content:space-between;align-items:baseline;gap:8px;flex-wrap:wrap">
          <div><a href="${esc(enUrl(prep.art.title))}" target="_blank" style="font-size:18px;font-weight:bold">${esc(prep.art.title)}</a>
            <span style="color:#54595d">· ${item.n ? `${fmt(item.n)} compatible research-grade observations` : prep.cands.some(x => !x.commons) ? 'no compatible research-grade observations; featured photos only' : 'no compatible iNaturalist photos'}${prep.commonsN ? ` · ${prep.commonsN} file${prep.commonsN === 1 ? '' : 's'} on Commons` : ''} · ${esc(item.group)}${prep.savedAt ? ` · photos saved ${new Date(prep.savedAt).toLocaleDateString()}` : ''}${prep.total > prep.cands.length && !item.wantAll ? ` · <a href="#" data-allph>show all ${fmt(prep.total)} photos</a>` : ''}</span></div>
          <span style="font-size:12px;padding:2px 8px;border-radius:3px;${wdOk ? 'background:#d5fdf4;color:#14866d' : 'background:#fef6e7;color:#ac6600'}">${wdOk ? 'Taxon from Wikidata' : 'Check the taxon'}</span>
        </div>
        <div>
          <div style="display:flex;flex-direction:column;gap:8px;min-width:0">
            <div data-lineage style="font-size:13px;color:#54595d;min-height:17px"></div>
            <div data-stage title="Drag a thumbnail here to add it as the second image (image2)" style="display:flex;gap:6px;height:420px;border-radius:3px;outline-offset:2px">
              ${[[sel, 'image', 2, card.main], ...(sel2 ? [[sel2, 'image2', 1, card.second]] : [])].map(([x, label, grow, idx]) => `<div data-slot="${idx}" style="position:relative;flex:${grow} 1 0;min-width:0;background:#eaecf0 url(&quot;${esc(cMedium(x))}&quot;) center/contain no-repeat;border-radius:3px">
                <a href="${esc(cLink(x))}" target="_blank" style="position:absolute;inset:0"><img data-big="${esc(card.toneOn?.[idx] && card.toneUrl?.[idx] ? card.toneUrl[idx] : big(x))}" alt="" style="width:100%;height:100%;object-fit:contain;opacity:0;transition:opacity .15s"></a>
                <span style="position:absolute;left:6px;top:6px;font:bold 11px sans-serif;background:${label === 'image' ? '#36c' : '#14866d'};color:#fff;border-radius:2px;padding:1px 5px">${label}</span>
                ${card.toneOn?.[idx] ? `<span data-tlabel style="position:absolute;left:6px;bottom:6px;font:bold 11px sans-serif;background:#ac6600;color:#fff;border-radius:2px;padding:1px 6px">${card.toneUrl?.[idx] ? `tone-corrected preview · ${label === 'image' ? 'T' : 'Shift+T'} for the original` : esc(card.toneMsg?.[idx] || 'tone-correcting…')}</span>` : ''}
                ${x.obs && !x.commons && !x.twin ? `<div data-crop="${idx}" style="position:absolute;inset:0;pointer-events:none"></div>` : ''}
                ${label === 'image2' ? '<span data-no2b title="Remove the second image" style="position:absolute;right:6px;top:6px;font:bold 13px sans-serif;background:rgba(0,0,0,.6);color:#fff;border-radius:2px;padding:0 6px;cursor:pointer">×</span>' : ''}
              </div>`).join('')}
            </div>
            ${[[card.main, 'image'], [card.second, 'image2']].filter(([i]) => i != null && card.toneOn?.[i]).map(([i, l]) => tonePanelHtml(card, i, sel2 ? l : '')).join('')}
            <div style="font-size:12px;color:#54595d">Main image: ${meta(sel)}${sel.featured ? ' · <b>featured on iNaturalist</b>' : ''}</div>
            ${[prep.cands[card.main], sel2].filter(x => x?.obs).map(x => killers.of(x.obs.user)).filter(Boolean).filter((k, i, a) => a.findIndex(y => y.obs === k.obs) === i).map(k => `<div style="background:#fee7e6;border-left:4px solid #d33;padding:5px 8px;font-size:12px">${killNote(k)}. Approving will ask for confirmation · <a href="#" data-untag="${esc(k.obs)}">remove the tag</a></div>`).join('')}
            <div data-dupes></div>
            <div style="display:flex;gap:6px;flex-wrap:wrap">${prep.cands.map((x, i) => `<div style="position:relative">
                <img data-pick="${i}" draggable="true" src="${esc(cSmall(x))}" title="${i < 9 ? `${i + 1}: ` : ''}${x.commons ? `on Commons: ${esc(x.file)} ${x.width}×${x.height}` : `${x.featured ? 'featured · ' : ''}${esc(x.photo.license_code)} ${photoDims(x.photo)} ★${x.obs.faves_count || 0}`} — click for the main image, drag onto the preview for image2" style="width:64px;height:64px;object-fit:cover;border-radius:3px;cursor:pointer;border:3px solid ${i === card.main ? '#36c' : i === card.second ? '#14866d' : 'transparent'};${isKill(x) ? KILL_STYLE.replace('opacity:.55', 'opacity:.7') : ''}">
                ${i < 9 ? `<span style="position:absolute;left:3px;top:2px;font:bold 10px sans-serif;color:#fff;text-shadow:0 0 3px #000">${i + 1}</span>` : ''}
                ${x.featured ? '<span title="Featured on iNaturalist" style="position:absolute;right:3px;top:2px;font:bold 11px sans-serif;color:#fc3;text-shadow:0 0 3px #000">★</span>' : ''}
                ${x.obs?.quality_grade && x.obs.quality_grade !== 'research' ? `<span title="Observation is ${x.obs.quality_grade === 'needs_id' ? 'Needs ID' : 'Casual'}" style="position:absolute;left:18px;top:2px;font:bold 9px sans-serif;background:#ac6600;color:#fff;border-radius:2px;padding:0 3px">${x.obs.quality_grade === 'needs_id' ? 'ID?' : 'cas'}</span>` : ''}
                ${x.commons || x.twin ? `<span title="${x.twinObs || x.twin ? 'On Commons and iNaturalist (same picture)' : 'Already on Commons'}" style="position:absolute;left:3px;bottom:3px;font:bold 9px sans-serif;background:#36c;color:#fff;border-radius:2px;padding:0 3px">${x.twinObs || x.twin ? 'C+i' : 'C'}</span>` : ''}
                <span data-pick2="${i}" title="Use as second image (image2)" style="position:absolute;right:3px;bottom:3px;font:bold 10px sans-serif;background:${i === card.second ? '#14866d' : 'rgba(0,0,0,.55)'};color:#fff;border-radius:2px;padding:0 3px;cursor:pointer">2</span></div>`).join('')}</div>
            <label style="font-size:12px;color:#54595d">Caption (image_caption)
              <input data-cap1 value="${esc(card.cap1)}" placeholder="No caption" style="display:block;width:100%;box-sizing:border-box;padding:5px;border:1px solid #a2a9b1;border-radius:2px;font:13px monospace;margin-top:2px"></label>
            ${sel2 ? `<div style="font-size:12px;color:#54595d">Second image (image2): ${meta(sel2)} · <a href="#" data-no2>remove</a></div>
              <label style="font-size:12px;color:#54595d">Caption (image2_caption)
              <input data-cap2 value="${esc(card.cap2)}" placeholder="No caption" style="display:block;width:100%;box-sizing:border-box;padding:5px;border:1px solid #a2a9b1;border-radius:2px;font:13px monospace;margin-top:2px"></label>` : ''}
            <div style="display:flex;gap:14px;flex-wrap:wrap">
              <label style="display:flex;gap:6px;align-items:center"><input type="checkbox" data-wd ${wdWikiPref.get() ? 'checked' : ''}> Also add to Wikidata${prep.tx.via === 'name' && prep.tx.qid ? ' (with the iNaturalist taxon ID, matched by name)' : ''}</label>
              <label style="display:flex;gap:6px;align-items:center"><input type="checkbox" data-th ${thankPref.get() ? 'checked' : ''}> Thank the observer on iNaturalist</label>
            </div>
          </div>
        </div>
        <div style="display:flex;gap:8px;justify-content:space-between;align-items:center;border-top:1px solid #eaecf0;padding-top:10px">
          <div style="font-size:12px;color:#54595d">Up next: ${visible().slice(1, 6).map(x => esc(x.title)).join(' · ') || '—'}</div>
          <div style="display:flex;gap:8px;flex:none">${hist.length ? btn('data-pv', '← <span style="color:#72777d">B</span>', '', ) : ''}${btn('data-sk', 'Skip <span style="color:#72777d">S</span>')}${btn('data-kl', `${killers.of(prep.cands[card.main]?.obs?.user) ? 'Untag' : 'Killer'} <span style="color:#72777d">K</span>`, 'color:#d33', )}${btn('data-rj', 'Reject <span style="color:#72777d">R</span>', 'color:#d33')}${btn('data-ok', '✓ Approve <span style="opacity:.75">A</span>', 'background:#36c;border-color:#36c;color:#fff')}</div>
        </div></div>`;
      showLineage(card);
      // Commons files of this taxon by the main photo's observer, shown as a warning on the card.
      { const c = card, x = prep.cands[card.main];
        if (!x.commons && !x.twin) observerFiles(x.obs.taxon?.name || prep.tx.taxon?.name, x.obs.user).then(async files => {
          const here = () => card === c && c.prep.cands[c.main] === x && main.querySelector('[data-dupes]');
          if (!here() || !files.length) return;
          here().innerHTML = `<div style="background:#fef6e7;border-left:4px solid #ac6600;padding:6px 8px;font-size:12px">${dupeHtml(files, x.obs.user)}<div style="color:#72777d;margin-top:4px">Comparing with this photo…</div></div>`;
          const same = await findSameOnCommons(x.obs, x.photo);
          const el = here();
          if (!el) return;
          const d = x.photo.original_dimensions || {};
          el.innerHTML = same
            ? `<div style="background:#eaf3ff;border-left:4px solid #36c;padding:6px 8px;font-size:12px">Same picture already on Commons: <a href="https://commons.wikimedia.org/wiki/File:${esc(encodeURIComponent(same.file.replace(/ /g, '_')))}" target="_blank">${esc(same.file)}</a> (${same.width}×${same.height}). Approve uses that file${same.upgrade ? ` and uploads iNaturalist’s larger original (${d.width}×${d.height}) over it as a new version` : same.assessed ? '; it is a featured, quality or valued image, so it is not overwritten' : ''}.</div>`
            : `<div style="background:#fef6e7;border-left:4px solid #ac6600;padding:6px 8px;font-size:12px">${dupeHtml(files, x.obs.user)}<div style="color:#72777d;margin-top:4px">None is this exact picture (compared by proportions and content), so Approve asks first.</div></div>`;
        }); }
      main.querySelectorAll('[data-pick]').forEach(el => {
        el.onclick = () => pick(+el.dataset.pick);
        el.ondragstart = e => { e.dataTransfer.setData('text/x-queue-pick', el.dataset.pick); e.dataTransfer.effectAllowed = 'copy'; };
      });
      // Large images: the medium size shows at once (as the box's background), the full size fades in when loaded.
      main.querySelectorAll('[data-big]').forEach(img => {
        const pre = new Image();
        pre.onload = () => { if (img.isConnected) { img.src = pre.src; img.style.opacity = '1'; } };
        pre.src = img.dataset.big;
      });
      wireTonePanels(card);
      wireCrops(card);
      const stage = main.querySelector('[data-stage]');
      stage.addEventListener('dragover', e => { if (e.dataTransfer.types.includes('text/x-queue-pick')) { e.preventDefault(); stage.style.outline = '3px dashed #14866d'; } });
      stage.addEventListener('dragleave', () => { stage.style.outline = ''; });
      stage.addEventListener('drop', e => {
        stage.style.outline = '';
        const i = e.dataTransfer.getData('text/x-queue-pick');
        if (i === '') return;
        e.preventDefault();
        if (+i !== card.main && +i !== card.second) pick2(+i);
      });
      const no2b = main.querySelector('[data-no2b]');
      if (no2b) no2b.onclick = e => { e.preventDefault(); e.stopPropagation(); pick2(card.second); };
      main.querySelectorAll('[data-pick2]').forEach(el => { el.onclick = e => { e.stopPropagation(); pick2(+el.dataset.pick2); }; });
      const c1 = main.querySelector('[data-cap1]'), c2 = main.querySelector('[data-cap2]');
      c1.oninput = () => { card.cap1 = c1.value; card.edited1 = true; preview(); };
      if (c2) c2.oninput = () => { card.cap2 = c2.value; card.edited2 = true; preview(); };
      const no2 = main.querySelector('[data-no2]');
      if (no2) no2.onclick = e => { e.preventDefault(); pick2(card.second); };
      main.querySelector('[data-wd]').onchange = e => wdWikiPref.set(e.target.checked);
      main.querySelector('[data-th]').onchange = e => thankPref.set(e.target.checked);
      main.querySelector('[data-sk]').onclick = skip;
      const pv = main.querySelector('[data-pv]');
      if (pv) { pv.title = `Previous: ${hist[hist.length - 1].title} (${hist[hist.length - 1].kind === 'approve' ? 'approved' : hist[hist.length - 1].kind === 'reject' ? 'rejected' : 'skipped'})`; pv.onclick = previous; }
      main.querySelector('[data-rj]').onclick = reject;
      const allph = main.querySelector('[data-allph]');
      if (allph) allph.onclick = e => { e.preventDefault(); item.wantAll = true; preps.delete(item.title); card = null; show(); };
      const kl = main.querySelector('[data-kl]');
      kl.title = prep.cands[card.main]?.obs ? `Tag the observer of the main photo (${prep.cands[card.main].obs.user?.login || '?'}) as having killed animals for observation ${prep.cands[card.main].obs.id}` : 'Not for files already on Commons';
      kl.onclick = toggleKiller;
      main.querySelectorAll('[data-untag]').forEach(a => { a.onclick = e => {
        e.preventDefault();
        const u = Object.entries(killers.all()).find(([, k]) => k.obs === a.dataset.untag);
        if (u) { killers.untag(u[0]); resortCard(); }
      }; });
      main.querySelector('[data-ok]').onclick = approve;
      preview();
    }

    // Default caption: "''Taxon'' in [[Place]]"; blank without a place (the taxon alone repeats the article title).
    // The caption needs a place lookup on iNaturalist; it runs at high priority, and Approve waits for it (up to
    // 20 s). Before, an approval made while the lookup was still queued behind background requests saved no caption.
    function fillCaption(which) {
      const c = card;
      if (!c) return;
      const p = fillCaptionNow(which, c);
      if (which === 1) c.capP1 = p; else c.capP2 = p;
      return p;
    }
    async function fillCaptionNow(which, c) {
      const x = c?.prep?.cands[which === 1 ? c.main : c.second];
      if (!x || (which === 1 ? c.edited1 : c.edited2)) return;
      const inp0 = card === c && main.querySelector(which === 1 ? '[data-cap1]' : '[data-cap2]');
      if (inp0 && !inp0.value && !x.commons && typeof x.obs._place !== 'string') inp0.placeholder = 'Caption loading…';
      if (x.commons) {   // a Commons file: its own caption (structured data), if it has one
        const text = x.caption || '';
        if (which === 1) c.cap1 = text; else c.cap2 = text;
        const inp = card === c && main.querySelector(which === 1 ? '[data-cap1]' : '[data-cap2]');
        if (inp) { inp.value = text; inp.placeholder = text ? '' : 'No caption'; }
        return;
      }
      const pl = await placeText(x.obs, 'high').catch(() => '');
      if (card !== c || (which === 1 ? c.edited1 : c.edited2) || x !== c.prep.cands[which === 1 ? c.main : c.second]) return;
      const t = x.obs.taxon || c.prep.tx.taxon;
      const text = buildCaption(x.obs, t, pl, which === 1 ? c.mode1 : c.mode2);
      if (which === 1) c.cap1 = text; else c.cap2 = text;
      const inp = main.querySelector(which === 1 ? '[data-cap1]' : '[data-cap2]');
      if (inp) { inp.value = text; inp.placeholder = ''; }
      preview();
    }
    // T: tone correction of the main photo on or off, with a preview made from iNaturalist's large size. On approval
    // with it on, the correction is made again from the full-size original after that's uploaded, and goes over it
    // as a new version.
    // Per photo (by its index among the card's photos): on/off, slider settings, the large size, the preview.
    // The large size is read once per photo; each change of the sliders makes a new preview from it (the latest wins).
    const slotEl = (i, sel) => main.querySelector(`[data-slot="${i}"] ${sel}`);
    async function tonePreview(c, i) {
      c.toneSrc ||= {}; c.toneMsg ||= {}; c.toneUrl ||= {};
      const x = c.prep.cands[i];
      c.toneSrc[i] ||= request('GET', x.photo.url.replace('/square.', '/large.'), { binary: true, priority: 'high' }).catch(e => { delete c.toneSrc[i]; throw e; });
      const src = await c.toneSrc[i], params = { ...c.toneP[i] }, key = JSON.stringify(params);
      const t = await toneCorrect(src.slice(0), m => { c.toneMsg[i] = m; const el = card === c && slotEl(i, '[data-tlabel]'); if (el && !c.toneUrl[i]) el.textContent = m; }, params);
      if (card !== c || !c.toneOn?.[i] || JSON.stringify(c.toneP[i]) !== key) return;
      if (c.toneUrl[i]) URL.revokeObjectURL(c.toneUrl[i]);
      c.toneUrl[i] = URL.createObjectURL(new Blob([t.bytes], { type: t.type }));
      const img = slotEl(i, 'img'), lab = slotEl(i, '[data-tlabel]');
      if (img) { img.src = c.toneUrl[i]; img.style.opacity = '1'; }
      if (lab) lab.textContent = `tone-corrected preview · ${i === c.main ? 'T' : 'Shift+T'} for the original`;
    }
    const toneTimers = {};
    function toneRefresh(c, i, wait = 0) {
      clearTimeout(toneTimers[i]);
      toneTimers[i] = setTimeout(() => tonePreview(c, i).catch(e => {
        c.toneOn[i] = false; log('tone preview', e);
        if (card === c) { renderCard(); alert('Tone correction unavailable for this photo: ' + (e.message || e)); }
      }), wait);
    }
    // T: the main photo; Shift+T: the second photo (image2). Each has its own sliders, starting from your last settings.
    function toggleTone(second = false) {
      const c = card, i = second ? c?.second : c?.main, x = i != null ? c?.prep?.cands[i] : null;
      if (!x || x.commons || x.twin) return;
      c.toneOn ||= {}; c.toneP ||= {};
      c.toneOn[i] = !c.toneOn[i];
      c.toneP[i] ||= { ...TONE_DEFAULTS, ...(opts.tone || {}) };
      renderCard();
      if (c.toneOn[i] && !c.toneUrl?.[i]) toneRefresh(c, i);
    }
    const toneFor = (c, i) => i != null && c.toneOn?.[i] && !c.prep.cands[i].commons && !c.prep.cands[i].twin ? { ...c.toneP[i] } : null;
    // Sliders under the photos, one row per photo with tone correction on.
    const TONE_SLIDERS = [
      ['strength', 'Strength', 0, 100, 5, v => v + '%'],
      ['cast', 'Colour-cast removal', 0, 100, 5, v => v + '%'],
      ['clip', 'Clipping', 0, 3, 0.1, v => v + '%'],
      ['gamma', 'Midtones', 0.5, 2, 0.05, v => (v > 1 ? 'brighter ' : v < 1 ? 'darker ' : '') + v],
      ['sat', 'Saturation', 0, 200, 5, v => v + '%'],
    ];
    function tonePanelHtml(c, i, label) {
      const P = c.toneP[i];
      return `<div data-tpanel="${i}" style="display:flex;gap:6px 16px;flex-wrap:wrap;align-items:center;font-size:12px;color:#54595d;background:#f8f9fa;border:1px solid #eaecf0;border-radius:3px;padding:6px 8px">
        ${label ? `<b style="font:bold 11px sans-serif;background:${label === 'image' ? '#36c' : '#14866d'};color:#fff;border-radius:2px;padding:1px 5px">${label}</b>` : ''}
        ${TONE_SLIDERS.map(([k, name, min, max, step, f]) => `<label style="display:flex;gap:6px;align-items:center">${name}
          <input type="range" data-tp="${k}" min="${min}" max="${max}" step="${step}" value="${P[k]}" style="width:110px">
          <span data-tpv="${k}" style="min-width:58px;color:#202122">${f(P[k])}</span></label>`).join('')}
        <a href="#" data-treset>reset</a></div>`;
    }
    function wireTonePanels(c) {
      for (const panel of main.querySelectorAll('[data-tpanel]')) {
        const i = +panel.dataset.tpanel;
        panel.querySelectorAll('[data-tp]').forEach(inp => {
          const [, , , , , f] = TONE_SLIDERS.find(x => x[0] === inp.dataset.tp);
          inp.oninput = () => { c.toneP[i][inp.dataset.tp] = +inp.value; panel.querySelector(`[data-tpv="${inp.dataset.tp}"]`).textContent = f(+inp.value); toneRefresh(c, i, 150); };
          inp.onchange = () => { opts.tone = { ...c.toneP[i] }; saveOpts(); inp.blur(); };
        });
        panel.querySelector('[data-treset]').onclick = e => { e.preventDefault(); c.toneP[i] = { ...TONE_DEFAULTS }; opts.tone = { ...c.toneP[i] }; saveOpts(); renderCard(); toneRefresh(c, i); };
      }
    }
    // Cropping: hover a photo and drag any edge (the handles show on hover); the crop is used on approval. "×" on the
    // label undoes it. The label says whether the crop is minor (goes over the upload) or becomes a new file.
    const cropFor = (c, i) => i != null && c.crop?.[i] && !c.prep.cands[i].commons && !c.prep.cands[i].twin ? { ...c.crop[i] } : null;
    if (!document.getElementById('inat-crop-css')) {
      const st = document.createElement('style'); st.id = 'inat-crop-css';
      st.textContent = '[data-slot] [data-ch]{opacity:0;transition:opacity .12s}[data-slot]:hover [data-ch],[data-ch].on{opacity:1}';
      document.head.appendChild(st);
    }
    function cropBox(slot) {   // where the picture sits inside the slot (object-fit: contain)
      const img = slot.querySelector('img'), W = slot.clientWidth, H = slot.clientHeight;
      const nw = img?.naturalWidth, nh = img?.naturalHeight;
      if (!nw || !nh || !W || !H) return null;
      const k = Math.min(W / nw, H / nh), w = nw * k, h = nh * k;
      return { x: (W - w) / 2, y: (H - h) / 2, w, h, nw, nh };
    }
    function layoutCrop(c, i) {
      const slot = main.querySelector(`[data-slot="${i}"]`), ov = slot?.querySelector('[data-crop]');
      if (!ov) return;
      const bx = cropBox(slot);
      if (!bx) { ov.innerHTML = ''; return; }
      const r = c.crop?.[i] || { x0: 0, y0: 0, x1: 1, y1: 1 }, cut = !!c.crop?.[i];
      const L = bx.x + r.x0 * bx.w, T = bx.y + r.y0 * bx.h, R = bx.x + r.x1 * bx.w, B = bx.y + r.y1 * bx.h;
      const shade = (l, t, w, h) => `<div style="position:absolute;left:${l}px;top:${t}px;width:${Math.max(0, w)}px;height:${Math.max(0, h)}px;background:rgba(0,0,0,.55)"></div>`;
      const bar = (e, l, t, w, h, cur) => `<div data-ch="${e}" style="position:absolute;left:${l}px;top:${t}px;width:${w}px;height:${h}px;cursor:${cur};pointer-events:auto;display:flex;align-items:center;justify-content:center"><div style="${e === 'l' || e === 'r' ? 'width:4px;height:40px;max-height:60%' : 'height:4px;width:40px;max-width:60%'};background:#fff;border:1px solid #000;border-radius:2px"></div></div>`;
      const d = c.prep.cands[i].photo?.original_dimensions, big = d ? Math.max(d.width, d.height) : 0;
      const ow = d ? (bx.nw >= bx.nh ? big : Math.min(d.width, d.height)) : 0, oh = d ? (bx.nw >= bx.nh ? Math.min(d.width, d.height) : big) : 0;
      const nf = !!c.crop?.[i]?.newFile;
      ov.innerHTML = (cut ? shade(bx.x, bx.y, bx.w, T - bx.y) + shade(bx.x, B, bx.w, bx.y + bx.h - B) + shade(bx.x, T, L - bx.x, B - T) + shade(R, T, bx.x + bx.w - R, B - T)
          + `<div style="position:absolute;left:${L}px;top:${T}px;width:${R - L}px;height:${B - T}px;outline:1px dashed #fff;box-shadow:0 0 0 1px rgba(0,0,0,.6)"></div>` : '')
        + bar('l', L - 8, T, 16, B - T, 'ew-resize') + bar('r', R - 8, T, 16, B - T, 'ew-resize') + bar('t', L, T - 8, R - L, 16, 'ns-resize') + bar('b', L, B - 8, R - L, 16, 'ns-resize')
        + (cut ? `<span style="position:absolute;right:6px;bottom:6px;font:bold 11px sans-serif;background:${nf ? '#6b4ba1' : '#14866d'};color:#fff;border-radius:2px;padding:1px 6px;pointer-events:auto">crop${ow ? ` ${Math.round((r.x1 - r.x0) * ow)}×${Math.round((r.y1 - r.y0) * oh)}` : ''} · ${nf ? 'new file' : 'over the upload'} <span data-cnew title="${nf ? 'Upload the crop over the upload instead' : 'Upload the crop as a separate new file, “… (cropped)”'}" style="cursor:pointer;margin-left:4px;text-decoration:underline">${nf ? 'overwrite instead' : 'new file instead'}</span> <span data-cundo title="Undo the crop" style="cursor:pointer;margin-left:4px">×</span></span>` : '');
      ov.querySelector('[data-cundo]')?.addEventListener('click', e => { e.preventDefault(); e.stopPropagation(); delete c.crop[i]; layoutCrop(c, i); });
      ov.querySelector('[data-cnew]')?.addEventListener('click', e => { e.preventDefault(); e.stopPropagation(); c.crop[i].newFile = !c.crop[i].newFile; layoutCrop(c, i); });
      ov.querySelectorAll('[data-ch]').forEach(h => h.addEventListener('pointerdown', e => {
        e.preventDefault(); e.stopPropagation();
        const edge = h.dataset.ch, b0 = cropBox(slot), sr = slot.getBoundingClientRect();
        if (!b0) return;
        c.crop ||= {};
        const cur = { ...(c.crop[i] || { x0: 0, y0: 0, x1: 1, y1: 1 }) };
        // Listening on the window: the handles are redrawn while you drag.
        const move = ev => {
          const fx = Math.min(1, Math.max(0, (ev.clientX - sr.left - b0.x) / b0.w)), fy = Math.min(1, Math.max(0, (ev.clientY - sr.top - b0.y) / b0.h));
          if (edge === 'l') cur.x0 = Math.min(fx, cur.x1 - 0.05); else if (edge === 'r') cur.x1 = Math.max(fx, cur.x0 + 0.05);
          else if (edge === 't') cur.y0 = Math.min(fy, cur.y1 - 0.05); else cur.y1 = Math.max(fy, cur.y0 + 0.05);
          c.crop[i] = { ...cur };
          layoutCrop(c, i);
        };
        const up = () => {
          window.removeEventListener('pointermove', move, true); window.removeEventListener('pointerup', up, true); window.removeEventListener('pointercancel', up, true);
          slot.dataset.cropping = ''; suppressClick = Date.now();
          const r2 = c.crop[i];
          if (r2 && r2.x0 < 0.003 && r2.y0 < 0.003 && r2.x1 > 0.997 && r2.y1 > 0.997) delete c.crop[i];   // back to the full picture
          layoutCrop(c, i);
        };
        slot.dataset.cropping = '1';
        window.addEventListener('pointermove', move, true); window.addEventListener('pointerup', up, true); window.addEventListener('pointercancel', up, true);
      }));
    }
    let suppressClick = 0;
    main.addEventListener('click', e => { if (Date.now() - suppressClick < 400 && e.target.closest('[data-slot]') && !e.target.closest('[data-crop]')) { e.preventDefault(); e.stopPropagation(); } }, true);
    function wireCrops(c) {
      for (const ov of main.querySelectorAll('[data-crop]')) {
        const i = +ov.dataset.crop, img = ov.parentElement.querySelector('img');
        img?.addEventListener('load', () => { if (card === c) layoutCrop(c, i); });
        layoutCrop(c, i);
      }
    }
    window.addEventListener('resize', () => { if (card?.prep) for (const ov of main.querySelectorAll('[data-crop]')) layoutCrop(card, +ov.dataset.crop); });
    function pick(i) {
      if (!card?.prep || i >= card.prep.cands.length) return;
      if (card.second === i) card.second = null;
      card.main = i; card.edited1 = false; card.cap1 = ''; card.mode1 = null;
      renderCard(); fillCaption(1);
    }
    function pick2(i) {
      if (!card?.prep || i == null || i >= card.prep.cands.length || i === card.main) return;
      if (card.second === i) { card.second = null; card.cap2 = ''; renderCard(); return; }
      card.second = i; card.edited2 = false; card.cap2 = '';
      renderCard(); fillCaption(2);
    }

    // Preview: the taxobox rendered with stand-in files, whose images are then swapped for the iNaturalist photos.
    let previewT = null;
    // The taxon's classification above the photo, main ranks from kingdom to genus (as an infobox lists them).
    // Names come from iNaturalist once and are kept.
    const TNAME_KEY = 'inatInfobox.taxonNames';
    const LINEAGE_RANKS = ['kingdom', 'phylum', 'class', 'order', 'family', 'subfamily', 'tribe', 'genus'];
    async function lineage(taxon, inatId) {
      const known = lsGet(TNAME_KEY, {});
      let ids = (taxon?.ancestor_ids || []).map(String);
      // Too few ancestors at hand (a card of Commons files only, or results saved before they were kept): read the
      // taxon, whose ancestors come with names and ranks.
      if (ids.length < 5 && inatId) {
        const r = await request('GET', `https://api.inaturalist.org/v1/taxa/${inatId}`, { priority: 'high' });
        const t = r.results?.[0];
        if (t?.ancestor_ids?.length) ids = t.ancestor_ids.map(String);
        for (const a of t?.ancestors || []) known[String(a.id)] = { name: a.name, rank: a.rank };
        if (taxon && t?.ancestor_ids) taxon.ancestor_ids = t.ancestor_ids;
      }
      if (!ids.length) return [];
      const missing = ids.filter(id => !known[id]);
      for (let k = 0; k < missing.length; k += 30) {
        const r = await request('GET', `https://api.inaturalist.org/v1/taxa/${missing.slice(k, k + 30).join(',')}`, { priority: 'high' });
        for (const t of r.results || []) known[String(t.id)] = { name: t.name, rank: t.rank };
      }
      if (missing.length) lsSet(TNAME_KEY, known);
      return ids.map(id => known[id]).filter(t => t && LINEAGE_RANKS.includes(t.rank));
    }
    // The "Scientific classification" rows of the article's own infobox, rendered by Wikipedia (one parse request,
    // no iNaturalist request): [{ rank, name }] from the first row (domain or kingdom) down to the last.
    async function infoboxClassification(art) {
      const ib = findInfobox(art.text || '');
      if (!ib) return [];
      const r = await en.post({ action: 'parse', title: art.title, text: art.text.slice(ib.t.start, ib.t.end), prop: 'text', contentmodel: 'wikitext',
        disablelimitreport: 1, disableeditsection: 1 });
      const doc = new DOMParser().parseFromString(r.parse?.text?.['*'] ?? r.parse?.text ?? '', 'text/html');
      const out = [];
      for (const table of doc.querySelectorAll('table.infobox')) {
        let on = false;
        for (const tr of table.querySelectorAll('tr')) {
          const th = tr.querySelector('th');
          if (th) { if (on) break; on = /scientific classification/i.test(th.textContent); continue; }
          const td = tr.querySelectorAll('td');
          if (!on || td.length < 2) continue;
          const rank = td[0].textContent.replace(/[:\s]+$/, '').trim(), name = td[1].textContent.replace(/\s+/g, ' ').trim();
          if (rank && name) out.push({ rank, name, it: !!td[1].querySelector('i') });
        }
        if (out.length) break;
      }
      return out;
    }
    function showLineage(c) {
      const t = c.prep.tx.taxon?.ancestor_ids ? c.prep.tx.taxon : c.prep.cands.find(x => x.obs)?.obs.taxon;
      if (c.lineage != null) { const el = main.querySelector('[data-lineage]'); if (el) el.innerHTML = c.lineage; return; }
      // The infobox's own classification; iNaturalist's when the infobox has none (or the parse fails).
      infoboxClassification(c.prep.art).catch(e => { dbg(`card ${c.item?.title || ''}: infobox classification failed, ${e.message || e}`); return []; })
        .then(async rows => rows.length ? rows : (await lineage(t || c.prep.tx.taxon, c.prep.tx.inatId)).map(x => ({ rank: x.rank, name: x.name, it: x.rank === 'genus' })))
        .then(list => {
        if (!list.length) dbg(`card ${c.item?.title || ''}: no classification found for the taxon`);
        const txt = list.map(x => `<span title="${esc(x.rank)}">${x.it ? `<i>${esc(x.name)}</i>` : esc(x.name)}</span>`).join(' › ');
        c.lineage = txt;
        const el = card === c && main.querySelector('[data-lineage]');
        if (el) el.innerHTML = txt;
      }).catch(e => log('lineage', e));
    }
    function preview() {
      if (!main.querySelector('[data-ibx]')) return;   // the infobox preview was removed from cards
      clearTimeout(previewT);
      previewT = setTimeout(async () => {
        const c = card;
        if (!c?.prep) return;
        const el = main.querySelector('[data-ibx]');
        const out = { image: { file: 'Example.jpg', caption: c.cap1, orig: null, replaced: true, raw: null } };
        if (c.second != null) out.image2 = { file: 'Example.png', caption: c.cap2, orig: null, replaced: true, raw: null };
        try {
          const text = writeSlots(c.prep.art.text, out);
          const ib = findInfobox(text);
          const html = await renderWikitext(c.prep.art.title, text.slice(ib.t.start, ib.t.end));
          if (card !== c || !el.isConnected) return;
          const root = mountHtml(el, html);
          el.style.background = '#fff';
          const sub = { 'Example.jpg': c.prep.cands[c.main], 'Example.png': c.second != null ? c.prep.cands[c.second] : null };
          root.querySelectorAll('img').forEach(img => {
            const k = Object.keys(sub).find(f => decodeURIComponent(img.src).includes(f));
            if (k && sub[k]) { img.removeAttribute('srcset'); img.src = sub[k].photo.url.replace('/square.', '/medium.'); img.style.objectFit = 'cover'; }
          });
        } catch (e) { if (el.isConnected) el.innerHTML = `<span style="color:#d33">Preview failed: ${esc(e.message || e)}</span>`; }
      }, 350);
    }

    function advance() { card = null; show(); }
    // Cards you skipped, rejected or approved this session, newest last, for "Previous".
    const hist = [];
    const remember = (kind, c, job) => { hist.push({ kind, title: c.item.title, card: c, job }); if (hist.length > 100) hist.shift(); };
    function skip() { if (card) { remember('skip', card); skipped.add(card.item.title); advance(); } }
    function reject() { if (card) { remember('reject', card); rejected.add(card.item.title); lsSet(QREJ, [...rejected]); advance(); } }
    // Back to the last card you acted on, with its photo choices and captions as you left them. A skip or a rejection
    // is simply taken back. An approval is cancelled if it is still waiting its turn; once its upload has started it
    // can't be taken back here, and the Review and undo screen is offered instead.
    function previous() {
      const h = hist.pop();
      if (!h) return;
      if (h.kind === 'approve' && h.job.started) {
        card = null;
        main.innerHTML = `<div style="${box};padding:16px"><b>${esc(h.title)}</b> was already being saved when you went back, so it can’t be taken back here.
          <div style="margin-top:10px">${btn('data-hu', 'Review and undo edits')} ${btn('data-hc', 'Continue')} ${hist.length ? btn('data-hp', '← Previous') : ''}</div></div>`;
        main.querySelector('[data-hu]').onclick = () => showUndo();
        main.querySelector('[data-hc]').onclick = () => show();
        main.querySelector('[data-hp]')?.addEventListener('click', previous);
        return;
      }
      if (h.kind === 'approve') h.job.cancelled = true;
      if (h.kind === 'reject') { rejected.delete(h.title); lsSet(QREJ, [...rejected]); }
      skipped.delete(h.title);
      card = { ...h.card, pinned: true, prep: null };
      show();
    }
    // K: tag (or untag) the observer of the main photo, for that observation. Their photos move to the end and the
    // main photo switches to the first untagged one; a card left with only tagged photos goes to the end of the line.
    function toggleKiller() {
      const c = card;
      const x = c?.prep?.cands[c.main];
      if (x?.obs?.user?.id == null) return;
      const k = killers.of(x.obs.user);
      if (k) {
        if (!confirm(`Remove the tag from ${x.obs.user.login}? (Tagged for observation ${k.obs}.)`)) return;
        killers.untag(x.obs.user.id);
      } else killers.tag(x.obs.user, x.obs.id);
      resortCard();
    }
    // X: put the main photo's observer on the blocked list; their photos leave this card and every later one.
    function blockObserver() {
      const c = card, x = c?.prep?.cands[c.main];
      if (x?.obs?.user?.id == null) return;
      const who = decodeEntities(x.obs.user.name || x.obs.user.login);
      const reason = prompt(`Block ${who}? Their photos won't be offered or uploaded anywhere. Reason (optional):`, '');
      if (reason === null) return;
      blocked.add(x.obs.user, reason);
      c.prep.cands = c.prep.cands.filter(y => !y.obs || !blocked.of(y.obs.user));
      if (!c.prep.cands.length) { autoNotes.push(`${c.item.title} (only photos from blocked observers)`); skipped.add(c.item.title); card = null; return show(); }
      c.main = 0; c.second = null; c.edited1 = false; c.cap1 = '';
      show();
    }
    function resortCard() {
      const c = card;
      if (!c?.prep) return;
      const m = c.prep.cands[c.main], s2 = c.second != null ? c.prep.cands[c.second] : null;
      sortCands(c.prep.cands);
      const first = c.prep.cands.findIndex(x => !isKill(x));
      c.main = isKill(m) && first >= 0 ? first : c.prep.cands.indexOf(m);
      c.second = s2 && !isKill(s2) && c.prep.cands.indexOf(s2) !== c.main ? c.prep.cands.indexOf(s2) : null;
      if (first < 0 && !c.item.killerDeferred) {
        c.item.killerDeferred = true;
        items.push(...items.splice(items.indexOf(c.item), 1));
        autoNotes.push(`${c.item.title} (moved to the end: only photos from tagged observers)`);
        card = null;
        return show();
      }
      show();
    }
    async function approve() {
      const c = card;
      if (!c?.prep || c.approving) return;
      const pendingCaps = [c.edited1 ? null : c.capP1, c.second != null && !c.edited2 ? c.capP2 : null].filter(Boolean);
      if (pendingCaps.length) {
        c.approving = true;
        const ab = main.querySelector('[data-ok]');
        if (ab) ab.textContent = 'Waiting for the caption…';
        await Promise.race([Promise.all(pendingCaps), sleep(20000)]);
        c.approving = false;
        if (card !== c) return;
      }
      const picks = [{ ...c.prep.cands[c.main], caption: c.cap1, tone: toneFor(c, c.main), crop: cropFor(c, c.main) }];
      if (c.second != null) picks.push({ ...c.prep.cands[c.second], caption: c.cap2, tone: toneFor(c, c.second), crop: cropFor(c, c.second) });
      const inatPicks = picks.filter(x => x.obs);
      if (!(await killerConfirm(picks.map(x => x.obs?.user || x.twinObs?.user).filter(Boolean)))) return;
      const checked = inatPicks.filter(x => !x.twin);
      const d = await dupeConfirm(checked.map(x => ({ taxonName: x.obs.taxon?.name || c.prep.tx.taxon?.name, user: x.obs.user, obs: x.obs, photo: x.photo })), true);
      if (!d) return;
      if (d.use) {   // the observer's Commons file instead of uploading this photo (caption kept, nothing uploaded)
        const i = picks.indexOf(checked[d.use.pick]);
        if (i >= 0) picks[i] = { commons: true, file: d.use.file, caption: picks[i].caption };
      }
      if (card !== c) return;
      const wantWd = main.querySelector('[data-wd]')?.checked, wantTh = main.querySelector('[data-th]')?.checked;
      skipped.add(c.item.title);
      const job = { cancelled: false, started: false };
      remember('approve', c, job);
      paced(() => approveJob(c.item, c.prep, picks, wantWd, wantTh), job);
      advance();
    }

    document.addEventListener('keydown', e => {
      if (e.key.toLowerCase() === 'b' && view === 'queue' && !card?.prep && !e.ctrlKey && !e.metaKey && !e.altKey
        && !/^(INPUT|TEXTAREA|SELECT)$/.test(e.target.tagName)) { e.preventDefault(); previous(); return; }
      if (!card?.prep || e.ctrlKey || e.metaKey || e.altKey) return;
      const typing = /^(INPUT|TEXTAREA|SELECT)$/.test(e.target.tagName);
      if (typing) { if (e.key === 'Escape') e.target.blur(); return; }
      if (card.prep.body) {
        const k = e.key.toLowerCase(), dg = /^Digit([1-9])$/.exec(e.code), n = card.prep.files.length;
        if (dg) { e.preventDefault(); bodyPick(+dg[1] - 1); }
        else if (/^Arrow(Right|Down)$/.test(e.key)) { e.preventDefault(); bodyPick((card.main + 1) % n); }
        else if (/^Arrow(Left|Up)$/.test(e.key)) { e.preventDefault(); bodyPick((card.main - 1 + n) % n); }
        else if (k === 'a') { e.preventDefault(); bodyApprove(); }
        else if (k === 'r') { e.preventDefault(); reject(); }
        else if (k === 's') { e.preventDefault(); skip(); }
        else if (k === 'b') { e.preventDefault(); previous(); }
        else if (k === 'c') { e.preventDefault(); main.querySelector('[data-cap1]')?.focus(); }
        return;
      }
      const d = /^Digit([1-9])$/.exec(e.code);
      if (d) { e.preventDefault(); (e.shiftKey ? pick2 : pick)(+d[1] - 1); return; }
      if (e.key === 'ArrowUp' || e.key === 'ArrowDown') {
        // Up/Down: the thumbnail in the row above or below, nearest the current one horizontally.
        e.preventDefault();
        const th = [...main.querySelectorAll('[data-pick]')];
        const cur = th[card.main];
        if (!cur) return;
        const r0 = cur.getBoundingClientRect(), down = e.key === 'ArrowDown';
        const rows = [...new Set(th.map(el => Math.round(el.getBoundingClientRect().top)))].sort((a, b) => a - b);
        const ri = rows.indexOf(Math.round(r0.top)) + (down ? 1 : -1);
        const row = rows[(ri + rows.length) % rows.length];
        const best = th.map((el, i) => ({ i, r: el.getBoundingClientRect() })).filter(x => Math.round(x.r.top) === row && x.i !== card.second)
          .sort((a, b) => Math.abs(a.r.left - r0.left) - Math.abs(b.r.left - r0.left))[0];
        if (best && best.i !== card.main) pick(best.i);
        return;
      }
      if (e.key === 'ArrowRight' || e.key === 'ArrowLeft') {
        e.preventDefault();
        const n = card.prep.cands.length, step = e.key === 'ArrowRight' ? 1 : -1;
        let i = card.main;
        do { i = (i + step + n) % n; } while (i === card.second && n > 2);
        if (i !== card.second) pick(i);
        return;
      }
      const k = e.key.toLowerCase();
      if (k === 'a') { e.preventDefault(); approve(); }
      else if (k === 'r') { e.preventDefault(); reject(); }
      else if (k === 's') { e.preventDefault(); skip(); }
      else if (k === 'b') { e.preventDefault(); previous(); }
      else if (k === 'k') { e.preventDefault(); toggleKiller(); }
      else if (k === 'x') { e.preventDefault(); blockObserver(); }
      else if (k === 'c') { e.preventDefault(); main.querySelector('[data-cap1]')?.focus(); }
      else if (k === 't') { e.preventDefault(); toggleTone(e.shiftKey); }
      else if (k === 'd' || k === 'm' || k === 'l' || k === 'g') {
        // Caption of the main image: D deceased individual, M mating, L larva, G damage; the same key again goes back.
        e.preventDefault();
        const m = { d: 'dead', m: 'mating', l: 'larva', g: 'damage' }[k];
        card.mode1 = card.mode1 === m ? null : m;
        card.edited1 = false;
        fillCaption(1);
      }
    });
    addEventListener('beforeunload', e => { if (pending) { e.preventDefault(); e.returnValue = ''; } });
    addEventListener('pagehide', () => flushCache());   // the last few results checked, before a reload or update
    setInterval(() => { if (!card && view === 'queue' && lstate && !lstate.done) waiting(); }, 1000);   // live step / countdown
    // Loader steps and pauses into the debug log, and the open log refreshed.
    let lastStepLog = '';
    setInterval(() => {
      if (lstate) {
        const st = `loader: ${lstate.done ? 'done' : loadPaused ? 'paused by you' : overBudget() ? 'stopped: daily budget reached' : lstate.paused ? 'paused (25 ready ahead)' : lstate.step || '…'} · ${lstate.checked}/${lstate.seen} checked · ${lstate.found} found`;
        const key = st.replace(/ · \d+\/\d+ checked · \d+ found$/, '');
        if (key !== lastStepLog) { lastStepLog = key; dbg(st); }
      }
      if (dbgOpen) {
        const pre = side.querySelector('[data-dbgpre]'), info = side.querySelector('[data-dbginfo]');
        if (pre) { const atTop = pre.scrollTop < 5; pre.textContent = DBG.slice(-200).reverse().join('\n'); if (atTop) pre.scrollTop = 0; }
        if (info) info.textContent = schedulerState();
      }
    }, 1000);
    const schedulerState = () => {
      const w = inatWaiters;
      return `iNaturalist: ${inatInFlight} in flight · waiting ${w.high.length} high / ${w.normal.length} normal / ${w.low.length} low · tokens ${inatTokens.toFixed(1)}`
        + (inatPausedUntil > Date.now() ? ` · rate-limit pause ${Math.ceil((inatPausedUntil - Date.now()) / 1000)} s` : '')
        + ` · ${fmt(inatRequests24h())} requests in 24 h · cards preparing: ${preps.size} · preload queue: ${preloadQ.length}`;
    };

    if (view === 'queue') load(); else show();
  }

  // ---------- enwiki: arriving from the Commons button ----------
  async function enwikiPage() {
    if (!pendingFile) return;
    await domReady();
    const clean = new URL(location.href);
    clean.searchParams.delete(PARAM);
    history.replaceState(history.state, '', clean);

    const bar = makeBar();
    const title = pageCfg('wgPageName');
    if (pageCfg('wgNamespaceNumber') !== 0 || !pageCfg('wgArticleId')) {
      bar.msg(`No article at “${String(title).replace(/_/g, ' ')}”.`, true);
      return;
    }
    let art, result;
    try {
      art = await loadArticle(title);
      result = setInfoboxImage(art.text, pendingFile, CONFIG.blankCaptionOnReplace);
    } catch (e) {
      bar.msg('Error: ' + (e.message || e), true);
      return;
    }
    if (result.action === 'same') { bar.msg(`Infobox already uses ${pendingFile}.`, true); return; }

    const summary = CONFIG.enSummary(pendingFile);
    const save = async () => {
      bar.busy('Saving…');
      try {
        await saveArticle(art, result.text, summary);
        location.href = wikiPath(art.title);
      } catch (e) {
        bar.msg('Save failed: ' + (e.message || e), true);
      }
    };
    const diff = async () => {
      const token = await en.token().catch(e => { bar.msg('Error: ' + e.message, true); });
      if (!token) return;
      const f = document.createElement('form');
      f.method = 'post';
      f.action = '/w/index.php?title=' + encodeURIComponent(art.title) + '&action=submit';
      const fields = {
        wpTextbox1: result.text, wpSummary: summary, wpDiff: '1', wpEditToken: token,
        wpStarttime: art.curTs.replace(/\D/g, ''), wpEdittime: art.baseTs.replace(/\D/g, ''),
        model: 'wikitext', format: 'text/x-wiki', wpUltimateParam: '1',
      };
      for (const [k, v] of Object.entries(fields)) {
        const i = document.createElement('input');
        i.type = 'hidden'; i.name = k; i.value = v; f.append(i);
      }
      document.body.append(f);
      f.submit();
    };
    if (CONFIG.autoSave) return save();
    const verb = result.action === 'replace' ? `Replace <b>${esc(result.oldImage)}</b> with` : 'Add';
    bar.confirm(`${verb} <b>${esc(pendingFile)}</b> in {{${esc(result.template)}}}?`, thumb(pendingFile, 160), save, diff);
  }

  function makeBar() {
    const el = document.createElement('div');
    el.style.cssText = 'position:fixed;top:0;left:0;right:0;z-index:10000;background:#fff;border-bottom:2px solid #36c;'
      + 'padding:10px 16px;display:flex;align-items:center;gap:14px;font:14px sans-serif;color:#202122;box-shadow:0 2px 6px rgba(0,0,0,.2);';
    document.body.append(el);
    let onKey = null;
    const close = () => { el.remove(); if (onKey) document.removeEventListener('keydown', onKey, true); };
    const btn = (label, primary, fn) => {
      const b = document.createElement('button');
      b.textContent = label;
      b.style.cssText = `padding:6px 14px;cursor:pointer;border-radius:2px;border:1px solid ${primary ? '#36c' : '#a2a9b1'};`
        + `background:${primary ? '#36c' : '#f8f9fa'};color:${primary ? '#fff' : '#202122'};font-weight:bold;`;
      b.onclick = fn;
      return b;
    };
    return {
      msg(text, dismissable) { el.textContent = text; if (dismissable) el.append(btn('Close', false, close)); },
      busy(text) { el.querySelectorAll('button').forEach(b => (b.disabled = true)); el.append(text); },
      confirm(html, img, onSave, onDiff) {
        el.innerHTML = `<img src="${esc(img)}" style="max-height:90px;max-width:160px"><span>${html}</span>`;
        const s = btn('Save (Enter)', true, onSave);
        el.append(s, btn('Review diff', false, onDiff), btn('Cancel (Esc)', false, close));
        onKey = e => {
          if (e.key === 'Enter') { e.preventDefault(); onSave(); }
          else if (e.key === 'Escape') close();
        };
        document.addEventListener('keydown', onKey, true);
        s.focus();
      },
    };
  }

  // Violentmonkey / Tampermonkey menu: open the photo queue from any page the script runs on.
  try {
    const reg = (typeof GM !== 'undefined' && GM.registerMenuCommand) || (typeof GM_registerMenuCommand !== 'undefined' && GM_registerMenuCommand);
    if (reg && window.top === window) reg('Open the iNaturalist photo queue', () => window.open(QUEUE_URL, '_blank'));
  } catch (e) { log('menu command not registered', e); }

  if (/(^|\.)inaturalist\.org$/.test(host)) inat();
  else if (host === 'commons.wikimedia.org') commonsPage();
  else if (host === 'en.wikipedia.org' && isQueuePage()) domReady().then(wikiQueue);
  else if (host === 'en.wikipedia.org') { enwikiPage(); if (!pendingFile && CONFIG.wikiDialog) wikiTaxonDialog(); }
})();
