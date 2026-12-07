-- Prove2me | solution 3 for WorkbookCorrected.plus_39224
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.08273+00:00
-- url     : https://prove2.me/submissions/09640714-cc7b-486a-94e9-a7c93523c851

import Mathlib.Tactic.NormNum
theorem solution : 2 * 81 = 162 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
