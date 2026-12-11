-- Prove2me | solution 3 for QuantumEpigenetics.T32_interphase_partial_fractions
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:06:50.809774+00:00
-- url     : https://prove2.me/submissions/03915894-ad34-4623-9527-95a73ff84a52

theorem solution (d p : Int) :
    (1 - d) * ((1 - p) * (d * p - 1)) + p * (d * p - 1) + d * d * (p * (1 - p)) = d - 1 := by
  have hA : (1 - p) * (d * p - 1) = d * p - 1 - d * (p * p) + p := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
    have hp : p * (d * p) = d * (p * p) := by rw [← Int.mul_assoc, Int.mul_comm p d, Int.mul_assoc]
    rw [hp]; omega
  have hB : (1 - d) * (d * p - 1 - d * (p * p) + p)
      = d * p - 1 - d * (p * p) + p - (d * (d * p) - d - d * (d * (p * p)) + d * p) := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_one]
  have hC : p * (d * p - 1) = d * (p * p) - p := by
    rw [Int.mul_sub, Int.mul_one]
    have hp : p * (d * p) = d * (p * p) := by rw [← Int.mul_assoc, Int.mul_comm p d, Int.mul_assoc]
    rw [hp]
  have hD : d * d * (p * (1 - p)) = d * (d * p) - d * (d * (p * p)) := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_assoc d d p, Int.mul_assoc d d (p * p)]
  rw [hA, hB, hC, hD]
  omega
