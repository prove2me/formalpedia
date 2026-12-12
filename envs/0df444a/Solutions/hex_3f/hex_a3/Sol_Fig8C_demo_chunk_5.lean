-- Prove2me | solution 1 for Fig8C.demo_chunk_5
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T20:03:28.062897+00:00
-- url     : https://prove2.me/submissions/7bf519ab-d608-498d-a003-4a1975983208

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runD hd 40 X5 DA5 DB5 DC5 = some (X6, DA6, DB6, DC6) := by decide +kernel
