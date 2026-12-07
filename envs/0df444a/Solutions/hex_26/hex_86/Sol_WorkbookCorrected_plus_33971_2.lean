-- Prove2me | solution 2 for WorkbookCorrected.plus_33971
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:19.006629+00:00
-- url     : https://prove2.me/submissions/78633979-72a9-49a4-85c3-a8f9806665b2

import Mathlib.Tactic.NormNum
theorem solution : 1019090 = 1019090 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
