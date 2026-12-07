-- Prove2me | solution 2 for WorkbookCorrected.plus_41596
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:07.340935+00:00
-- url     : https://prove2.me/submissions/ca10c8d7-08de-4da1-bea7-16ad1198d0a8

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.choose 13 2 = 78 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
