-- Prove2me | solution 1 for ExtremalPolynomialGeometry.legParDiagWeightSum_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:39:00.414256+00:00
-- url     : https://prove2.me/submissions/fa14d753-a94b-4479-8c5e-5cd4ef455ecc

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution :
    ∀ n : Nat, 6 * legParDiagWeightSum n = n * (n + 1) * (n + 2) * (n + 3) * (n ^ 2 + 3 * n - 1)
  | 0 => rfl
  | 1 => by decide
  | n + 2 => by
    have ih := solution n
    simp only [legParDiagWeightSum]
    cases n with
    | zero => decide
    | succ n' =>
      have hsub1 : (n' + 1) ^ 2 + 3 * (n' + 1) ≥ 1 := by omega
      have hsub2 : (n' + 3) ^ 2 + 3 * (n' + 3) ≥ 1 := by omega
      grind
