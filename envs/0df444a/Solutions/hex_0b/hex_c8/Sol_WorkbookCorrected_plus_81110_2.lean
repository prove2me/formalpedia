-- Prove2me | solution 2 for WorkbookCorrected.plus_81110
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:47:17.611017+00:00
-- url     : https://prove2.me/submissions/ae132230-15e4-4bf0-aaff-9ddee034ec26

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : 8 * (Nat.factorial 10) * (Nat.factorial 2) = 8 * (Nat.factorial 10) * (Nat.factorial 2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
