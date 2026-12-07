-- Prove2me | solution 2 for WorkbookCorrected.plus_23474
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:50.348701+00:00
-- url     : https://prove2.me/submissions/35e4f8fc-901d-4b06-a8d2-1839bb3d616c

import Mathlib.Tactic.NormNum
theorem solution : 9 * 1 + 90 * 2 + 900 * 3 + 1008 * 4 = 6921 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
