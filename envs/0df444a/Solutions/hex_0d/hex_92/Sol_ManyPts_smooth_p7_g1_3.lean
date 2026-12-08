-- Prove2me | solution 3 for ManyPts.smooth_p7_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:43:46.512636+00:00
-- url     : https://prove2.me/submissions/7815d92a-39ae-4d85-8130-5ea2454e934a

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [3,0,0,1] [5] [0,3] 7 = true := by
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
  | (try unfold bezoutOK; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
