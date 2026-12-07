-- Prove2me | solution 2 for WorkbookCorrected.plus_23959
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.4202+00:00
-- url     : https://prove2.me/submissions/ec7ac949-f158-4bbe-8acf-2bbf0c871cec

import Mathlib.Tactic.NormNum
theorem solution : 53130 = 53130 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
