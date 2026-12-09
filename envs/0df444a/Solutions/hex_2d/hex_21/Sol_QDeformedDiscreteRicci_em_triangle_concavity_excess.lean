-- Prove2me | solution 1 for QDeformedDiscreteRicci.em_triangle_concavity_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:13:51.220532+00:00
-- url     : https://prove2.me/submissions/b3a3546b-0415-46fb-9a69-d98266d706fe

import Theorems.hex_c8.hex_89.Thm_QDeformedDiscreteRicci_int_mul_nonneg

open QDeformedDiscreteRicci

theorem solution (c th_ab u : Int) (hc : 0 ≤ c) :
    (c - th_ab) * (u * u) + 2 * th_ab * (u * u) = (c + th_ab) * (u * u)
      ∧ th_ab * (u * u) ≤ (c + th_ab) * (u * u) := by
  have heq : (c - th_ab) * (u * u) + 2 * th_ab * (u * u) = (c + th_ab) * (u * u) := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_assoc 2]; omega
  constructor
  · exact heq
  · rw [Int.add_mul]
    have hu2 : 0 ≤ u * u := by
      by_cases hu : 0 ≤ u
      · exact int_mul_nonneg hu hu
      · have hnu : 0 ≤ -u := by omega
        have := int_mul_nonneg hnu hnu
        rw [Int.neg_mul_neg] at this; exact this
    have hcu : 0 ≤ c * (u * u) := int_mul_nonneg hc hu2
    omega
