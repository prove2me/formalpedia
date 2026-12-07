-- Prove2me | solution 2 for WorkbookCorrected.plus_1078
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:15.231154+00:00
-- url     : https://prove2.me/submissions/ce54d958-233d-4026-b5c4-13df40ce77f8

import Mathlib.Tactic.NormNum
theorem solution : 343400 = 343400 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
