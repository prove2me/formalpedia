-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:00:39.809634+00:00
-- url     : https://prove2.me/submissions/372350a7-dcaa-491f-96ab-4b2fd9358f7e


theorem solution (z : Int) : z * z ≥ 0 := by
  rcases Int.le_total 0 z with h | h
  · exact Int.mul_nonneg h h
  · have h2 := Int.mul_nonneg (show 0 ≤ -z by omega) (show 0 ≤ -z by omega)
    have e : (-z) * (-z) = z * z := Int.neg_mul_neg z z
    omega
