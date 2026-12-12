-- Prove2me | solution 1 for Fig8C.curv_chunk_0
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:58:04.101772+00:00
-- url     : https://prove2.me/submissions/68469dfa-2501-4129-9cdb-5b9c92b009ac

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data
import Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : run hd chkCurvBase 40 X0 = some X1 := by decide +kernel
