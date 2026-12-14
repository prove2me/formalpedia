-- Prove2me | solution 2 for ThreeSum.LightOriginalBucketFilter.good_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:51.29143+00:00
-- url     : https://prove2.me/submissions/3369400d-4b7c-407e-8d57-4b75fa571766

import Mathlib
import Definitions.hex_13.hex_dd.Def_Submission_ThreeSum_LightHistogram
import Definitions.hex_2a.hex_2b.Def_Submission_ThreeSum_LightOriginalBucketFilter
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightOriginalBucketFilter
open Light
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 120000
set_option maxRecDepth 10000
theorem solution (keys counts : ℕ → ℕ) : good keys counts 0=[] := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
