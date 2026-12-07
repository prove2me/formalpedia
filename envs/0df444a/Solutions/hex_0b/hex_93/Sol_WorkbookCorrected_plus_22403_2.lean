-- Prove2me | solution 2 for WorkbookCorrected.plus_22403
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:44.094765+00:00
-- url     : https://prove2.me/submissions/3067c3a7-fc1d-4fb5-868c-e4f05e988b25

import Mathlib.Tactic.NormNum
theorem solution : 25 + 23 + 21 + 19 + 17 + 15 + 13 + 11 + 9 + 7 + 5 + 3 + 1 = 169 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
