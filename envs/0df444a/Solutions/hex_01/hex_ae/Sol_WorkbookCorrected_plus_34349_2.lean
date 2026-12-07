-- Prove2me | solution 2 for WorkbookCorrected.plus_34349
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:23.635783+00:00
-- url     : https://prove2.me/submissions/e13cdc1a-417d-4da9-9e14-855882c4eadd

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (650 : ℕ) + 325 - 268 = 707 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
