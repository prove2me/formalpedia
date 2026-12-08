-- Prove2me | solution 1 for GlobalTheory.ShFam.FlagCheck.dim_count
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:44:47.31347+00:00
-- url     : https://prove2.me/submissions/66959442-09c1-4698-8a92-8845705a69a7

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution (f p q : ℕ) :
    f * ((p + q) * (p + q - 1) / 2) =
      f * p * q + f * (p * (p - 1) / 2) + f * (q * (q - 1) / 2) := by
  have h (a b : ℕ) : (a + b).choose 2 = a * b + a.choose 2 + b.choose 2 := by
    induction a with
    | zero => simp
    | succ a ih =>
      simp only [Nat.succ_add, Nat.choose_succ_succ, Nat.choose_one_right, ih]
      ring
  rw [← Nat.choose_two_right, ← Nat.choose_two_right, ← Nat.choose_two_right, h]
  ring

