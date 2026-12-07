-- Prove2me | solution 2 for WorkbookCorrected.plus_19389
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:21.20662+00:00
-- url     : https://prove2.me/submissions/eef63a1e-ddda-43a5-8138-e307b9ca3494

import Mathlib.Tactic.NormNum
theorem solution : 1 + 20 + 400 + 8000 + 160000 = 168421 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
