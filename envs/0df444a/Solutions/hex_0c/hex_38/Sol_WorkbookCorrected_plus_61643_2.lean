-- Prove2me | solution 2 for WorkbookCorrected.plus_61643
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:13.966505+00:00
-- url     : https://prove2.me/submissions/a47923c9-91b5-4157-9c7f-4ee7b806874f

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (52 : ℕ) * 5 + 4 * 73 + 8 * 26 = 760 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
