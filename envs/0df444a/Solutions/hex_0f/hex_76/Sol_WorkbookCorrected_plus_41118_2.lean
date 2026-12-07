-- Prove2me | solution 2 for WorkbookCorrected.plus_41118
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:19.494977+00:00
-- url     : https://prove2.me/submissions/7cb253d3-9c2b-4dc9-9c86-4ceb14c877eb

import Mathlib.Tactic.NormNum
theorem solution : 4 * 1 * 3 * 5 = 60 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
