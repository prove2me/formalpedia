-- Prove2me | solution 3 for QseriesFormalization.Ch10.eps_maps_boundary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:44:32.923113+00:00
-- url     : https://prove2.me/submissions/e67196cd-ee7b-4b58-b68c-cbb67cc79e21

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_11.hex_38.Def_QseriesFormalization_Ch10_EmbeddingSigns
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
theorem solution : PhiInt.eps * PhiInt.mk (-1) 2 = PhiInt.mk 1 3 := by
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
  | (try unfold PhiInt.eps; try unfold PhiInt.mk; first | rfl | ring | abel | norm_num | simp_all | grind)
