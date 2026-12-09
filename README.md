# WikiNat

A userscript (Violentmonkey, Firefox) that connects iNaturalist, Wikimedia Commons, English Wikipedia and Wikidata to add photos to taxon infoboxes.

- **iNaturalist:** a panel on observation pages to upload a photo to Commons and set it as the article's infobox image; Wikipedia mode on the observation search, showing which taxa lack an infobox image, with a button to send them to the queue.
- **Wikipedia:** a dialog on taxon articles listing compatible iNaturalist photos and Commons files; a photo queue at `Special:BlankPage/iNat-queue` for working through articles without an infobox image by keyboard.
- **Commons:** a button on file pages to use the file in the matching article's infobox.

Only CC0, CC BY and CC BY-SA photos are offered. Edit summaries name the interface and script version.

## Install

Open [`inat-commons-infobox.user.js`](https://raw.githubusercontent.com/ezraiiiiiiiiiiii/WikiNat/main/inat-commons-infobox.user.js) with Violentmonkey installed. Updates install automatically from this repository.
