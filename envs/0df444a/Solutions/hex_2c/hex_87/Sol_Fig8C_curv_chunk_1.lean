-- Prove2me | solution 1 for Fig8C.curv_chunk_1
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:58:05.145017+00:00
-- url     : https://prove2.me/submissions/37f1e425-2f3f-4bef-bda6-7447acf97de1

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data
import Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : run hd chkCurvBase 40 X1 = some X2 := by decide +kernel
