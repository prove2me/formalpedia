-- Prove2me | solution 2 for WorkbookCorrected.plus_67980
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:50.584598+00:00
-- url     : https://prove2.me/submissions/fc17e3bd-5abc-4464-8938-6630d2f804ed

import Mathlib.Data.Nat.Factorial.Basic
theorem solution : Nat.factorial 8 / (Nat.factorial 2 * Nat.factorial 2) = 10080 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
