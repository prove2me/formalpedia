-- Prove2me | solution 3 for WorkbookCorrected.plus_24602
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:17:25.400575+00:00
-- url     : https://prove2.me/submissions/d8a87da1-d578-4002-8871-55d2f8d05d4c

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : 12 * 10 * 8 * 6 * 4 / (Nat.factorial 5) = 192 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
