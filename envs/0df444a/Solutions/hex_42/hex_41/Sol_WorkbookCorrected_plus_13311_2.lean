-- Prove2me | solution 2 for WorkbookCorrected.plus_13311
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:25.964622+00:00
-- url     : https://prove2.me/submissions/77fd4ba8-f056-4044-b5a5-f1d880ad2f1e

import Mathlib.Tactic.NormNum
theorem solution : 0 + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12 = 78 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
