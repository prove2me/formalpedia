-- Prove2me | solution 2 for DistanceKemeny.negative_type_deficit_nonneg_and_stability
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:10:27.15231+00:00
-- url     : https://prove2.me/submissions/f9cdd7d1-6b6a-479c-af10-975b3a243240

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem solution (d M : Int)
    (hlo : M ≤ d) (hhi : d ≤ 2 * M) :
    0 ≤ (d - M) * (2 * M - d) ∧
    d * ((d - M) * (2 * M - d)) ≤ 2 * M * ((d - M) * (2 * M - d)) := by
  have h1 : 0 ≤ d - M := by omega
  have h2 : 0 ≤ 2 * M - d := by omega
  have hprod : 0 ≤ (d - M) * (2 * M - d) := Int.mul_nonneg h1 h2
  constructor
  · exact hprod
  · have hdiff : 0 ≤ (2 * M - d) * ((d - M) * (2 * M - d)) := Int.mul_nonneg h2 hprod
    rw [Int.sub_mul] at hdiff
    omega
