-- Prove2me | solution 2 for QseriesFormalization.Ch10.B_coeff_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:50.148533+00:00
-- url     : https://prove2.me/submissions/2ee18de7-d3fc-408d-a4e9-58922304f03c

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000
theorem solution : BCoeff 3 = -2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
