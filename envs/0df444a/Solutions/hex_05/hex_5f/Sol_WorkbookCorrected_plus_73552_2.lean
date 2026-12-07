-- Prove2me | solution 2 for WorkbookCorrected.plus_73552
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:57:12.581019+00:00
-- url     : https://prove2.me/submissions/d9b0c60e-f508-4275-811d-ea71862da850

import Mathlib.Data.Nat.Factorial.Basic
theorem solution : Nat.factorial 10 / (Nat.factorial 4 * Nat.factorial 3 * Nat.factorial 2 * Nat.factorial 1) = 12600 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
