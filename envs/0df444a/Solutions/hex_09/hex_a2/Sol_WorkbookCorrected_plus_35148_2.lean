-- Prove2me | solution 2 for WorkbookCorrected.plus_35148
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:43:14.824943+00:00
-- url     : https://prove2.me/submissions/34568373-aa1d-4dd5-ae36-021be7d0f568

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 10 4) - ((Nat.choose 6 4) + (Nat.choose 4 1) * (Nat.choose 6 3)) = 115 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
