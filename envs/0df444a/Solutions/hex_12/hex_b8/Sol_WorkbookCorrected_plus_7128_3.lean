-- Prove2me | solution 3 for WorkbookCorrected.plus_7128
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:05.411715+00:00
-- url     : https://prove2.me/submissions/ec479b44-7c6c-4c68-8409-bb5afa62e70b

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.factorial 9) / (5 * 4 * 3 * 4 * 3 * 2 * 3 * 2 * 1) = 42 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
