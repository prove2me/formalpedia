-- Prove2me | solution 3 for WorkbookCorrected.plus_47605
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:12.634477+00:00
-- url     : https://prove2.me/submissions/dacbbe8f-7b22-4d2a-a3e2-b535fc230d00

import Mathlib.Tactic.NormNum
theorem solution : 10 = 10 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
