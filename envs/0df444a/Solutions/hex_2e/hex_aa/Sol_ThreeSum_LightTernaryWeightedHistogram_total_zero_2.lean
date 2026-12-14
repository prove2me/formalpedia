-- Prove2me | solution 2 for ThreeSum.LightTernaryWeightedHistogram.total_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:52.86449+00:00
-- url     : https://prove2.me/submissions/71ad950c-e8ca-49f7-be29-c77407f994b0

import Mathlib
import Definitions.hex_13.hex_dd.Def_Submission_ThreeSum_LightHistogram
import Definitions.hex_f7.hex_d4.Def_Submission_ThreeSum_LightTernaryWeightedHistogram
set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryWeightedHistogram
open Light Finset
open scoped BigOperators
set_option maxHeartbeats 120000
theorem solution (key : ℕ → ℕ) (weight : ℕ → ℤ) (r : ℕ) :
    total key weight r 0=0 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
