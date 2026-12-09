-- Prove2me | solution 1 for MagneticMedianPlatonic.thm1_parity_hl_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:59:30.194921+00:00
-- url     : https://prove2.me/submissions/3c5de468-ce38-4f67-825a-1eaec074ea6e

theorem solution
    (m k t Q1 Q2 S : Int)
    (hm : 0 ≤ m) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hQ1 : m * (t * t) ≤ Q1)
    (hS : m * t ≤ S)
    (hCS : S * S ≤ k * Q2) :
    m * (m + k) * (t * t) ≤ k * (Q1 + Q2) := by
  have hmt_nn : 0 ≤ m * t := Int.mul_nonneg hm ht
  have hS_nn : 0 ≤ S := Int.le_trans hmt_nn hS
  have hsq : (m * t) * (m * t) ≤ S * S := by
    have h1 : (m * t) * (m * t) ≤ (m * t) * S := Int.mul_le_mul_of_nonneg_left hS hmt_nn
    have h2 : (m * t) * S ≤ S * S := Int.mul_le_mul_of_nonneg_right hS hS_nn
    exact Int.le_trans h1 h2
  have hQ2 : (m * t) * (m * t) ≤ k * Q2 := Int.le_trans hsq hCS
  have hkQ1 : k * (m * (t * t)) ≤ k * Q1 := Int.mul_le_mul_of_nonneg_left hQ1 hk
  have hid1 : (m * t) * (m * t) = m * m * (t * t) := by
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm t m t]
  have hid2 : k * (m * (t * t)) = m * k * (t * t) := by
    rw [← Int.mul_assoc, Int.mul_comm k m]
  have hid3 : m * (m + k) * (t * t) = m * m * (t * t) + m * k * (t * t) := by
    simp only [Int.mul_add, Int.add_mul]
  have hid4 : k * (Q1 + Q2) = k * Q1 + k * Q2 := Int.mul_add k Q1 Q2
  omega
