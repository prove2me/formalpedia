-- Prove2me | solution 2 for WorkbookCorrected.plus_8869
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:20.832744+00:00
-- url     : https://prove2.me/submissions/2789a9d1-8292-41b2-bd7d-1d2564129c90

import Mathlib.Data.Nat.Factorial.Basic
theorem solution : Nat.factorial 3 = 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
