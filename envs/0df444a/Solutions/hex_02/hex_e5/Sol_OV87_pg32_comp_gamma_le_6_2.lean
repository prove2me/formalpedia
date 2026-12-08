-- Prove2me | solution 2 for OV87.pg32_comp_gamma_le_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:31:53.479482+00:00
-- url     : https://prove2.me/submissions/0d14f5bf-d313-40d3-8318-494f56391623

import Definitions.hex_dd.hex_68.Def_OV87

open OV87
theorem solution :
    dominatesBip compMask compMask [0, 1, 3] [7, 1, 3] = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
