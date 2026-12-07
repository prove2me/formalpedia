-- Prove2me | solution 2 for WorkbookCorrected.plus_56436
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:13.70869+00:00
-- url     : https://prove2.me/submissions/82166ba6-4dae-41b9-9ef1-5da2ba4205f1

import Mathlib.Tactic.NormNum
theorem solution : 1155 = 1155 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
