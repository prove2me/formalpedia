-- Prove2me | solution 2 for N4Code.colVal_col1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:56.073198+00:00
-- url     : https://prove2.me/submissions/ca1e19ec-9fe8-4632-99b1-08f4aa1a1289

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
theorem solution : colVal col1 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
