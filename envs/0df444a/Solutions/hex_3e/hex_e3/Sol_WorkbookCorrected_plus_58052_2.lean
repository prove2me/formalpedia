-- Prove2me | solution 2 for WorkbookCorrected.plus_58052
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:33:21.053625+00:00
-- url     : https://prove2.me/submissions/2c811f86-5c3d-4d4b-8ab7-3f4488bb69db

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.factorial 8 - (4 * Nat.factorial 7 - 2 * Nat.factorial 6) = 21600 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
