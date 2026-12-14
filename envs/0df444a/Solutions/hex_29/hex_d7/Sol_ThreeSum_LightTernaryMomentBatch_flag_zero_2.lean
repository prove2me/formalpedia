-- Prove2me | solution 2 for ThreeSum.LightTernaryMomentBatch.flag_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:44.159239+00:00
-- url     : https://prove2.me/submissions/3d4cfe27-9b99-45af-9cb2-609bd3005d7a

import Mathlib
import Definitions.hex_3a.hex_68.Def_Submission_ThreeSum_LightTernaryMomentRow
import Definitions.hex_8d.hex_83.Def_Submission_ThreeSum_LightTernaryMomentBatch
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightTernaryMomentBatch
open Light FiniteMomentZeroDetector
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 120000
theorem solution (hit : ℕ→Prop) : flag hit 0=0 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
