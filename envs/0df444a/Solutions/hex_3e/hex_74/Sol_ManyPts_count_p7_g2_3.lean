-- Prove2me | solution 3 for ManyPts.count_p7_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:43.513615+00:00
-- url     : https://prove2.me/submissions/2222dcf8-906a-488b-b991-f4d5880adcf2

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : npoints [1,0,0,0,0,0,1] 7 = 16 := by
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
