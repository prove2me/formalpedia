-- Prove2me | solution 2 for HodgeComputer.PolarizedK3Remainder.normalChart_X0_pow_ten_S_partials
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T11:14:30.346214+00:00
-- url     : https://prove2.me/submissions/87a15e41-2105-47c0-9a67-f2b93a973de5

import Definitions.hex_47.hex_d1.Def_HodgeComputerPolarizedK3Remainder
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

set_option autoImplicit false
set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.PolarizedK3Remainder.n

noncomputable section

open HodgeComputer HodgeComputer.PolarizedK3Remainder MvPolynomial

private abbrev X0 : AmbientPoly n := X (R := ℂ) (0 : Fin 6)

theorem solution :
    let S : AmbientPoly n := (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (10 : ℕ)
    (∀ j : Fin 5, pderiv (j.succ) S = 0) ∧
      pderiv (0 : Fin 6) S =
        C (10 : ℂ) * (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (9 : ℕ) := by
  constructor
  · intro j
    have hj : (j.succ : Fin 6) ≠ (0 : Fin 6) := Fin.succ_ne_zero j
    change pderiv (j.succ) (X0 ^ 10) = 0
    rw [pderiv_pow]
    simp [X0, pderiv_X, hj]
  · change pderiv (0 : Fin 6) (X0 ^ 10) = C (10 : ℂ) * X0 ^ 9
    rw [pderiv_pow, pderiv_X]
    simp only [Pi.single_eq_same, mul_one, X0]
    have hpow : (10 : ℕ) - 1 = 9 := by decide
    simp only [hpow]
    -- Match pretty-printed ↑10 in the goal
    have hC : (↑(10 : ℕ) : AmbientPoly n) = C (10 : ℂ) :=
      (map_natCast (C : ℂ →+* AmbientPoly n) 10).symm
    rw [hC]
