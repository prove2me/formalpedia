-- Prove2me | solution 3 for QseriesFormalization.Ch10.B_coeff_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:22:11.061995+00:00
-- url     : https://prove2.me/submissions/883b8406-3d85-4bf8-87f5-1f8e4ade81a0

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000
theorem solution : BCoeff 3 = -2 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold BCoeff; first | rfl | ring | abel | norm_num | simp_all | grind)
