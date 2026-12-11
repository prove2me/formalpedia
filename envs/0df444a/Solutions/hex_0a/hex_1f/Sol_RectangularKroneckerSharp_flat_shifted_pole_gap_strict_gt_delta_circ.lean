-- Prove2me | solution 1 for RectangularKroneckerSharp.flat_shifted_pole_gap_strict_gt_delta_circ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:00:44.567963+00:00
-- url     : https://prove2.me/submissions/fe87334e-e206-4cad-8ad5-88652bcf925e

theorem solution (m u : Int) (hm : m ≥ 5) (hu : u ≥ 2) :
    m * m - 2 * m + 2 < u * (m * m - 2 * m + u) ∧
    m * m - 2 * m + 2 < 2 * (m * m) - 6 * m + 2 ∧
    2 * (m * m) - 8 * m + 3 ≤ (m - 1) * (m * m - 3 * m - 3) ∧
    (m ≥ 6 → m * m - 2 * m + 2 < 2 * (m * m) - 8 * m + 3) ∧
    (25 : Int) - 3 > 17 := by
  have hsq : m * m ≥ 5 * m := Int.mul_le_mul_of_nonneg_right hm (by omega)
  have hcube : m * (m * m) ≥ 5 * (m * m) := Int.mul_le_mul_of_nonneg_right hm (by omega)
  have h1 : u * (m * m - 2 * m + u) ≥ 2 * (m * m - 2 * m + 2) :=
    Int.mul_le_mul hu (by omega) (by omega) (by omega)
  have h3exp : (m - 1) * (m * m - 3 * m - 3) = m * (m * m) - 4 * (m * m) + 3 := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_comm m (3 * m), Int.mul_assoc 3 m m]
    omega
  have h3ge : 2 * (m * m) - 8 * m + 3 ≤ (m - 1) * (m * m - 3 * m - 3) := by
    rw [h3exp]
    by_cases hm5 : m = 5
    · subst hm5; omega
    · have hm6 : m ≥ 6 := by omega
      have hc6 : m * (m * m) ≥ 6 * (m * m) := Int.mul_le_mul_of_nonneg_right hm6 (by omega)
      omega
  refine ⟨by omega, by omega, h3ge, ?_, by omega⟩
  intro hm6
  have hsq6 : m * m ≥ 6 * m := Int.mul_le_mul_of_nonneg_right hm6 (by omega)
  omega
