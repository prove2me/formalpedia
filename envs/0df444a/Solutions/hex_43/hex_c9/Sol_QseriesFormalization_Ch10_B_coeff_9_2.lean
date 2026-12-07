-- Prove2me | solution 2 for QseriesFormalization.Ch10.B_coeff_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:38.868737+00:00
-- url     : https://prove2.me/submissions/1bc55c0d-b3f6-4754-8781-f9c3c379c68f

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000
theorem solution : BCoeff 9 = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
