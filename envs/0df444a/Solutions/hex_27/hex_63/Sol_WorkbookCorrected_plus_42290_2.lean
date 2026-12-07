-- Prove2me | solution 2 for WorkbookCorrected.plus_42290
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:06:24.280818+00:00
-- url     : https://prove2.me/submissions/a1b032d5-c001-4c10-a973-0ce2b3385227

import Mathlib.Tactic.NormNum
theorem solution : 1 + 2 + 4 + 8 + 16 + 7 + 14 + 3 + 6 + 12 + 24 + 23 + 21 + 17 + 9 + 18 + 11 + 22 + 19 + 13 = 250 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
