-- Prove2me | solution 2 for WorkbookCorrected.plus_4044
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.382301+00:00
-- url     : https://prove2.me/submissions/e3148d71-efec-48bf-ae73-532662969e1c

import Mathlib.Tactic.NormNum
theorem solution : 10100 = 10100 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
