-- Prove2me | solution 4 for BroughanRH.moebius
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-28T17:47:51.044188+00:00
-- url     : https://prove2.me/submissions/60954eca-28a9-4000-bd6d-d77150dbc677

import Mathlib
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_46.hex_54.Thm_moebius_summatory_rpow_bound_of_riemannHypothesis

theorem solution :
    ∀ ε : ℝ, 0 < ε →
      Asymptotics.IsBigO Filter.atTop
        (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ))
        (fun N : ℕ => (N : ℝ) ^ (1 / 2 + ε)) :=
  moebius_summatory_rpow_bound_of_riemannHypothesis mathlib_riemannHypothesis
