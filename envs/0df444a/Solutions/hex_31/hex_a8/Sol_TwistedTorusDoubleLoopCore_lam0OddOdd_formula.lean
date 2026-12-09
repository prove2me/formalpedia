-- Prove2me | solution 1 for TwistedTorusDoubleLoopCore.lam0OddOdd_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:36:43.653039+00:00
-- url     : https://prove2.me/submissions/c4bbdd75-0d5c-4c41-bd50-6e1a33957557

import Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW

open TwistedTorusDoubleLoopCore

theorem solution (p r : Nat) :
    4 * lam0OddOdd p r = (2 * p + 1 + (2 * r + 1)) * ((2 * p + 1) * (2 * r + 1) - 1) := by
  unfold lam0OddOdd
  have h1 : (2 * p + 1) * (2 * r + 1) - 1 = 2 * (2 * p * r + p + r) := by
    have hmul : (2 * p + 1) * (2 * r + 1) = 4 * (p * r) + 2 * p + 2 * r + 1 := by
      have c1 : (2 * p) * (2 * r) = 4 * (p * r) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm p 2 r, ← Nat.mul_assoc]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, c1]
      omega
    have h2 : 2 * p * r = 2 * (p * r) := Nat.mul_assoc 2 p r
    omega
  have h2 : 2 * p + 1 + (2 * r + 1) = 2 * (p + r + 1) := by omega
  rw [h1, h2]
  have h3 : (2 * (p + r + 1)) * (2 * (2 * p * r + p + r))
            = 4 * ((p + r + 1) * (2 * p * r + p + r)) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (p + r + 1) 2 _, ← Nat.mul_assoc]
  exact h3.symm
