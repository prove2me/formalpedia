-- Prove2me | solution 2 for WorkbookCorrected.plus_42954
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:44.028594+00:00
-- url     : https://prove2.me/submissions/5b181139-adab-4590-a3ba-8d3ca987ad25

import Mathlib.Tactic.NormNum
theorem solution : 5 + 80 + 90 + 20 + 1 = 196 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
