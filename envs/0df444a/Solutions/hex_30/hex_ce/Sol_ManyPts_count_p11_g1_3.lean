-- Prove2me | solution 3 for ManyPts.count_p11_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:43.390073+00:00
-- url     : https://prove2.me/submissions/06d915b4-348d-490f-b005-edd51e99c07a

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : npoints [3,1,0,1] 11 = 18 := by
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
  | (try unfold npoints; first | rfl | ring | abel | norm_num | simp_all | grind)
