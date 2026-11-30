-- Prove2me | solution 3 for BroughanRH.moebius
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-11-23T18:33:55.364721+00:00
-- url     : https://prove2.me/submissions/544a858b-148b-42ad-95cf-536bc96efd57

import Theorems.hex_d3.hex_18.Thm_riemann_hypothesis
import Theorems.hex_46.hex_54.Thm_moebius_summatory_rpow_bound_of_riemannHypothesis

theorem solution :
    ∀ ε : ℝ, 0 < ε →
      Asymptotics.IsBigO Filter.atTop
        (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ))
        (fun N : ℕ => (N : ℝ) ^ (1 / 2 + ε)) :=
  moebius_summatory_rpow_bound_of_riemannHypothesis riemann_hypothesis
