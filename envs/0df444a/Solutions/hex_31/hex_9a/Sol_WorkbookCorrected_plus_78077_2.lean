-- Prove2me | solution 2 for WorkbookCorrected.plus_78077
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:50.313349+00:00
-- url     : https://prove2.me/submissions/aebbca8d-cec0-492a-be33-3aaff40f4b60

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (6 : ℕ) * 1 + 10 * 1 + 15 * 1 + 7 * 3 = 52 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
