-- Prove2me | solution 2 for BroughanRH.moebius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:26:13.130904+00:00
-- url     : https://prove2.me/submissions/bff19e15-c33b-48e3-a358-7944152c441b

import Mathlib
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_46.hex_54.Thm_moebius_summatory_rpow_bound_of_riemannHypothesis

theorem solution :
    ∀ ε : ℝ, 0 < ε →
      Asymptotics.IsBigO Filter.atTop
        (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ))
        (fun N : ℕ => (N : ℝ) ^ (1 / 2 + ε)) :=
  moebius_summatory_rpow_bound_of_riemannHypothesis mathlib_riemannHypothesis
