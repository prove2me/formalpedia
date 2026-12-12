-- Prove2me | solution 1 for Fig8C.demo_chunk_0
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T20:03:22.152217+00:00
-- url     : https://prove2.me/submissions/4a45c648-03ad-4bb2-a4b8-abdb60b0bc9b

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runD hd 40 X0 A0 B0 C0 = some (X1, DA1, DB1, DC1) := by decide +kernel
