-- Prove2me | solution 2 for WorkbookCorrected.plus_58179
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:25:15.868503+00:00
-- url     : https://prove2.me/submissions/b1c3ef33-b950-4c05-8f61-6a46b149a7f5

import Mathlib.Data.Nat.Factorial.Basic
theorem solution : Nat.factorial 5 / (Nat.factorial 2 * Nat.factorial 2) = 30 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
