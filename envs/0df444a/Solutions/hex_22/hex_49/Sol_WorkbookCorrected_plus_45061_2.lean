-- Prove2me | solution 2 for WorkbookCorrected.plus_45061
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:17.820561+00:00
-- url     : https://prove2.me/submissions/40e9aee3-8509-487d-a31a-23924b4e26b5

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 5 3) - 1 = 9 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
