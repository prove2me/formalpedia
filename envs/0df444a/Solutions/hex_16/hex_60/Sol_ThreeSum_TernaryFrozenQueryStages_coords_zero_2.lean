-- Prove2me | solution 2 for ThreeSum.TernaryFrozenQueryStages.coords_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:43.61824+00:00
-- url     : https://prove2.me/submissions/f4376e1b-af68-442a-b07d-7597a6721218

import Mathlib
import Definitions.hex_d6.hex_a0.Def_Submission_ThreeSum_TernaryCodeSemantics
import Definitions.hex_22.hex_f5.Def_Submission_ThreeSum_TernaryReconstruction
import Definitions.hex_ec.hex_41.Def_Submission_ThreeSum_TernaryFrozenQueryStages
set_option autoImplicit false
open ThreeSum ThreeSum.TernaryFrozenQueryStages
open ThreeSum.TernaryJointType ThreeSum.TernaryQuery ThreeSum.TernaryReconstruction
set_option maxHeartbeats 120000
theorem solution (N : ℕ) : coords N 0=[] := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
