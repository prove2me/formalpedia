-- Prove2me | solution 1 for Fig8C.demo_chunk_9
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T20:03:32.486552+00:00
-- url     : https://prove2.me/submissions/27838e63-52a0-444f-a82c-cfbbb80d0da2

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runD hd 40 X9 DA9 DB9 DC9 = some (X10, DA10, DB10, DC10) := by decide +kernel
