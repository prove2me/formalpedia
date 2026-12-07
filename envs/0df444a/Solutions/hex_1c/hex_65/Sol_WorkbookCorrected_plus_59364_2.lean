-- Prove2me | solution 2 for WorkbookCorrected.plus_59364
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:13.63054+00:00
-- url     : https://prove2.me/submissions/f6bfb5a6-839b-4c8d-93cc-6cb6f184fa23

import Mathlib.Tactic.NormNum
theorem solution : 2 ^ 8 = 256 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
