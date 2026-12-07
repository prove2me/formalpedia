-- Prove2me | solution 2 for WorkbookCorrected.plus_4695
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:52.372043+00:00
-- url     : https://prove2.me/submissions/f96027c7-c0e6-4c69-91c1-47e597d05961

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (8 : ℕ) ^ 2 * 9 ^ 2 = 5184 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
