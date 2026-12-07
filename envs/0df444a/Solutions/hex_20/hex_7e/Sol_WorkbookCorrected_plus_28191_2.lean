-- Prove2me | solution 2 for WorkbookCorrected.plus_28191
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:07.656091+00:00
-- url     : https://prove2.me/submissions/bef60fc7-a756-476a-b272-bb6ef0460aa6

import Mathlib.Tactic.NormNum
theorem solution : 1 + 6 + 15 + 20 + 15 + 6 + 1 = 64 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
