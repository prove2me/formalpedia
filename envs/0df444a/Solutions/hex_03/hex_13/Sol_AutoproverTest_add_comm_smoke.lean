-- Prove2me | solution 1 for AutoproverTest.add_comm_smoke
-- status  : ACCEPTED   (prove)
-- author  : @sattath
-- created : 2026-10-06T21:19:04.589881+00:00
-- url     : https://prove2.me/submissions/d43a52b7-bcef-4607-ae7e-d35a8d8a557a

import Mathlib

theorem solution (a b : ℕ) : a + b = b + a := by
  exact Nat.add_comm a b
