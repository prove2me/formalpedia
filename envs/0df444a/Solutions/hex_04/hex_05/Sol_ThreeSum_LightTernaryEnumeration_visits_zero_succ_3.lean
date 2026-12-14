-- Prove2me | solution 3 for ThreeSum.LightTernaryEnumeration.visits_zero_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:34:38.332728+00:00
-- url     : https://prove2.me/submissions/68cab10f-6bd6-4b16-9289-ab83cee7ebc7

import Mathlib
import Definitions.hex_21.hex_d0.Def_Submission_ThreeSum_LightSubsetEnumeration
import Definitions.hex_54.hex_dd.Def_Submission_ThreeSum_TernaryAddresses
import Definitions.hex_08.hex_4f.Def_Submission_ThreeSum_LightTernaryEnumeration
set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryEnumeration
open Light ThreeSum.TernaryEnumeration ThreeSum.TernaryAddresses
open ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}
set_option maxHeartbeats 120000
theorem solution (N : ℕ) : visits (N+1) 0 = 1+visits N 0 := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
