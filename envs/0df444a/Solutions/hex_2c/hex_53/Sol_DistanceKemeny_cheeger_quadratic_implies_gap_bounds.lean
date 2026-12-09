-- Prove2me | solution 1 for DistanceKemeny.cheeger_quadratic_implies_gap_bounds
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:10:58.243419+00:00
-- url     : https://prove2.me/submissions/7b40b10f-e1fc-4fd3-ba41-d713d21d6faa

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny
theorem solution (R M : Int)
    (hR : 0 < R) (hM : 0 < M)
    (hcheeg : M * M < 9 * R * (2 * M - R)) :
    (3 * (M - R)) * (3 * (M - R)) < 8 * (M * M) ∧ M < 18 * R := by
  have hRR : 0 < R * R := Int.mul_pos hR hR
  constructor
  · grind
  · apply Classical.byContradiction; intro h
    have h1 : 18 * R * M ≤ M * M := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
#print axioms solution
