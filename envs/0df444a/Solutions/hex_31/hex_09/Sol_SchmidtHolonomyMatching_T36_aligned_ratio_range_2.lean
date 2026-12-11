-- Prove2me | solution 2 for SchmidtHolonomyMatching.T36_aligned_ratio_range
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:40:48.903846+00:00
-- url     : https://prove2.me/submissions/15db538a-1f6a-4c9d-9b3f-8a4fdf2cc6c5

theorem solution (p q d : Int)
    (_hd : 2 ≤ d) (_hq : 0 < q) (hlo : q ≤ d * p) (hhi : p ≤ q) :
    d * (2 * q - p) ≤ (2 * d - 1) * q ∧ (2 * q - p) ≥ q := by
  constructor
  · have hid : (2 * d - 1) * q - d * (2 * q - p) = d * p - q := by
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_assoc]
      rw [Int.mul_left_comm d 2 q]
      omega
    omega
  · omega
