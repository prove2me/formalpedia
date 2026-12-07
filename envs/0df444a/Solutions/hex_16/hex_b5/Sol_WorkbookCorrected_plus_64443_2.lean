-- Prove2me | solution 2 for WorkbookCorrected.plus_64443
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:38:51.860662+00:00
-- url     : https://prove2.me/submissions/692ed01c-47fe-4ece-8d02-89b523d42e59

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.factorial 10 / (Nat.factorial 2) ^ 3 - 3 * Nat.factorial 9 / (Nat.factorial 2) ^ 2 + 3 * Nat.factorial 8 / Nat.factorial 2 - Nat.factorial 7 = 236880 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
