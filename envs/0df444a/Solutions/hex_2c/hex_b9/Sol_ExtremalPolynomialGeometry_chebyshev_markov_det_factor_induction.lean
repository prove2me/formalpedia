-- Prove2me | solution 1 for ExtremalPolynomialGeometry.chebyshev_markov_det_factor_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:37:09.215498+00:00
-- url     : https://prove2.me/submissions/abd2026a-bfff-410e-8254-9178400ff7ff

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution :
    ∀ m : Nat, chebDetRec (m + 1) = 2 ^ (2 * m + 1) * (fact (m + 1)) ^ 2
  | 0 => by decide
  | m + 1 => by
    have ih := solution m
    change chebDetRec (m + 1) * (4 * (m + 2) ^ 2) = 2 ^ (2 * (m + 1) + 1) * (fact (m + 2)) ^ 2
    rw [ih]
    have hpow : 2 ^ (2 * (m + 1) + 1) = 2 ^ (2 * m + 1) * 4 := by
      have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [h1, Nat.pow_add]
    have hf : fact (m + 2) = (m + 2) * fact (m + 1) := rfl
    rw [hpow, hf]
    grind
