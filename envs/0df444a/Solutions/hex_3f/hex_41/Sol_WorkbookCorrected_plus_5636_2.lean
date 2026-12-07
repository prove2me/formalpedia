-- Prove2me | solution 2 for WorkbookCorrected.plus_5636
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:11:14.160479+00:00
-- url     : https://prove2.me/submissions/55fd9948-a954-47da-8be8-1890e5847bc1

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 10 2) * 2 ^ 8 = 11520 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
