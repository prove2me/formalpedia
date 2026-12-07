-- Prove2me | solution 1 for TestCleanOpen2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:31.901557+00:00
-- url     : https://prove2.me/submissions/2c3b933e-cfbb-4265-b839-1ea3393b2bc5

import Mathlib
theorem solution (n : Nat) : n + 0 = n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
