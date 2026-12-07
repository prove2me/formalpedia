-- Prove2me | solution 2 for WorkbookCorrected.plus_67208
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:31.365478+00:00
-- url     : https://prove2.me/submissions/c0565274-163c-4ecd-8772-9bee7deb3a19

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 14 2) ^ 2 = 8281 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
