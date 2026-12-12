-- Prove2me | solution 1 for ExtremalPolynomialGeometry.nikolskii_markov_r2_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:35:32.699384+00:00
-- url     : https://prove2.me/submissions/c6981269-cc0f-4696-8b91-2c10c20a4019

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution :
    ∀ m : Nat, 5 * nikSumR2 (m + 2) = ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) ^ 2
  | 0 => by decide
  | m + 1 => by
    have ih := solution m
    change 5 * (nikSumR2 (m + 2) + (2 * (m + 3) + 1) * ((m + 2) * (m + 3) * (m + 4) * (m + 5)) ^ 2)
           = ((m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ^ 2
    grind
