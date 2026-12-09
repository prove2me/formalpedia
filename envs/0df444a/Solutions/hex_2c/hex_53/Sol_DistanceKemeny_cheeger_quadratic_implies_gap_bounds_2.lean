-- Prove2me | solution 2 for DistanceKemeny.cheeger_quadratic_implies_gap_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:11:45.056709+00:00
-- url     : https://prove2.me/submissions/13e585ec-5ef2-4fd7-bab5-9c80fabf1e0d

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem solution (R M : Int)
    (hR : 0 < R) (hM : 0 < M)
    (hcheeg : M * M < 9 * R * (2 * M - R)) :
    (3 * (M - R)) * (3 * (M - R)) < 8 * (M * M) ∧ M < 18 * R := by
  have hsq_R : 0 < R * R := Int.mul_pos hR hR
  have hexp1 : 9 * R * (2 * M - R) = 18 * R * M - 9 * (R * R) := by
    rw [Int.mul_sub]
    have c1 : 9 * R * (2 * M) = 18 * R * M := by
      rw [Int.mul_assoc 9 R (2 * M), Int.mul_left_comm R 2 M, ← Int.mul_assoc 9 2 (R * M), Int.mul_assoc 18 R M]
      rfl
    have c2 : 9 * R * R = 9 * (R * R) := Int.mul_assoc 9 R R
    rw [c1, c2]
  have hexp2 : (3 * (M - R)) * (3 * (M - R)) = 9 * (M * M) - 18 * R * M + 9 * (R * R) := by
    have a1 : (3 * (M - R)) * (3 * (M - R)) = 9 * ((M - R) * (M - R)) := by
      rw [Int.mul_assoc 3 (M - R) (3 * (M - R)), Int.mul_left_comm (M - R) 3 (M - R), ← Int.mul_assoc 3 3 ((M - R) * (M - R))]
      rfl
    have a2 : (M - R) * (M - R) = M * M - 2 * R * M + R * R := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm M R, Int.mul_assoc 2 R M]
      omega
    rw [a1, a2, Int.mul_add, Int.mul_sub]
    have a3 : 9 * (2 * R * M) = 18 * R * M := by
      rw [← Int.mul_assoc 9 (2 * R) M, ← Int.mul_assoc 9 2 R]
      rfl
    rw [a3]
  constructor
  · omega
  · have hmul : M * M < (18 * R) * M := by omega
    by_cases hlt : M < 18 * R
    · exact hlt
    · have hle : 18 * R ≤ M := by omega
      have hdiff : 0 ≤ (M - 18 * R) * M := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul] at hdiff
      omega
