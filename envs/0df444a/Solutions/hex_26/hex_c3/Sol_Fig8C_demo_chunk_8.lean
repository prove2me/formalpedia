-- Prove2me | solution 1 for Fig8C.demo_chunk_8
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T20:03:31.316112+00:00
-- url     : https://prove2.me/submissions/8a7a3bbc-e6d9-418e-b852-0be06579e03b

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runD hd 40 X8 DA8 DB8 DC8 = some (X9, DA9, DB9, DC9) := by decide +kernel
