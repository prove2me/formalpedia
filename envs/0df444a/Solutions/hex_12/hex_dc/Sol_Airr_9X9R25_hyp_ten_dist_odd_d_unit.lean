-- Prove2me | solution 1 for Airr_9X9R25.hyp_ten_dist_odd_d_unit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:34:48.378374+00:00
-- url     : https://prove2.me/submissions/4785e51f-4224-4f31-a9fe-dc3165f96881

theorem solution (d j c : Int)
    (h : (d - 2 * j) * c = -1) :
    ((d - 2 * j = 1 ∧ c = -1) ∨ (d - 2 * j = -1 ∧ c = 1)) := by
  by_cases hpos : d - 2 * j ≥ 2
  · have hc_neg : c ≤ -1 ∨ c ≥ 0 := by omega
    rcases hc_neg with hc1 | hc0
    · have hle : (d - 2 * j) * c ≤ (d - 2 * j) * (-1) := Int.mul_le_mul_of_nonneg_left hc1 (by omega)
      omega
    · have hnn : 0 ≤ (d - 2 * j) * c := Int.mul_nonneg (by omega) hc0
      omega
  · by_cases hneg : d - 2 * j ≤ -2
    · have hc_cases : c ≤ 0 ∨ c ≥ 1 := by omega
      rcases hc_cases with hc0 | hc1
      · have hnn : 0 ≤ (d - 2 * j) * c := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) hc0
        omega
      · have hpos2 : 2 ≤ -(d - 2 * j) := by omega
        have hle : (-(d - 2 * j)) * 1 ≤ (-(d - 2 * j)) * c := Int.mul_le_mul_of_nonneg_left hc1 (by omega)
        have hnegm : (-(d - 2 * j)) * c = -((d - 2 * j) * c) := Int.neg_mul (d - 2 * j) c
        omega
    · have hcase : d - 2 * j = -1 ∨ d - 2 * j = 0 ∨ d - 2 * j = 1 := by omega
      rcases hcase with hm1 | h0 | hp1
      · right; exact ⟨hm1, by rw [hm1] at h; omega⟩
      · rw [h0, Int.zero_mul] at h; contradiction
      · left; exact ⟨hp1, by rw [hp1] at h; omega⟩
