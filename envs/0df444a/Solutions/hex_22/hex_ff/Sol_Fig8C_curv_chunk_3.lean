-- Prove2me | solution 1 for Fig8C.curv_chunk_3
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:58:07.371433+00:00
-- url     : https://prove2.me/submissions/caf80ac7-b2b8-4576-978f-0eb87f95b464

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data
import Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : run hd chkCurvFar 40 X3 = some X4 := by decide +kernel
