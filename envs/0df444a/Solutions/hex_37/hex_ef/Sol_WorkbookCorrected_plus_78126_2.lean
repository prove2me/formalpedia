-- Prove2me | solution 2 for WorkbookCorrected.plus_78126
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:22.993653+00:00
-- url     : https://prove2.me/submissions/bf2d705c-93a2-4078-87f3-c94dda44dfdd

import Mathlib.Data.Nat.Choose.Basic
theorem solution : Nat.choose 12 5 = 792 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
