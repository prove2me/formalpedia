-- Prove2me | solution 2 for ThreeSum.LightOriginalBucketFilter.bad_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:51.313052+00:00
-- url     : https://prove2.me/submissions/8baae88f-8415-4f7b-8053-a413da09a440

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
theorem solution (keys counts : ℕ → ℕ) : bad keys counts 0=[] := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
