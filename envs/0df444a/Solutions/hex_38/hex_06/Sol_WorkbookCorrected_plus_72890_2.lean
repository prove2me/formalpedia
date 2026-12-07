-- Prove2me | solution 2 for WorkbookCorrected.plus_72890
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:27.250241+00:00
-- url     : https://prove2.me/submissions/c0dad249-d2f2-439f-93ee-24c5124871dc

import Mathlib.Data.Nat.Factorial.Basic
theorem solution : Nat.factorial 15 % 1000 = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
