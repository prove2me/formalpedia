-- Prove2me | solution 1 for DistanceKemeny.negative_type_deficit_nonneg_and_stability
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:09:11.592839+00:00
-- url     : https://prove2.me/submissions/008eac99-f4b9-46ee-9ae7-bfc44b3b7ddc

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny
theorem solution (d M : Int)
    (hlo : M ≤ d) (hhi : d ≤ 2 * M) :
    0 ≤ (d - M) * (2 * M - d) ∧
    d * ((d - M) * (2 * M - d)) ≤ 2 * M * ((d - M) * (2 * M - d)) := by
  have h1 : 0 ≤ (d - M) * (2 * M - d) := Int.mul_nonneg (by omega) (by omega)
  exact ⟨h1, Int.mul_le_mul_of_nonneg_right hhi h1⟩
#print axioms solution
