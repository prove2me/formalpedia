-- Prove2me | solution 1 for Fig8C.cert_chunk_6
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:23:09.242829+00:00
-- url     : https://prove2.me/submissions/4dd4676a-d2ce-4a25-bc4f-b6dad3eadeae

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runS hd h2I chkFar 40 X6 N6 = some (X7, N7) := by decide +kernel
