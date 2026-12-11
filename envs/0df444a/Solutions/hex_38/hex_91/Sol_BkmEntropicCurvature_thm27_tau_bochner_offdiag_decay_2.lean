-- Prove2me | solution 2 for BkmEntropicCurvature.thm27_tau_bochner_offdiag_decay
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:23:52.967297+00:00
-- url     : https://prove2.me/submissions/b3588d82-8d72-4554-9100-46606d229651

theorem solution (tau w : Int) (htau : tau > 0) (hw : w ≠ 0) :
    1 + tau * tau * w * w > tau * tau := by
  have hw2 : w * w >= 1 := by
    by_cases hp : w > 0
    · have : w >= 1 := by omega
      have h1 := Int.mul_le_mul this this (by omega) (by omega)
      omega
    · have hn : -w >= 1 := by omega
      have h1 := Int.mul_le_mul hn hn (by omega) (by omega)
      have heq : (-w) * (-w) = w * w := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
  have ht2 : tau * tau >= 1 := by
    have : tau >= 1 := by omega
    have h1 := Int.mul_le_mul this this (by omega) (by omega)
    omega
  have hprod : tau * tau * (w * w) >= tau * tau * 1 := Int.mul_le_mul_of_nonneg_left hw2 (by omega)
  have hassoc : tau * tau * w * w = tau * tau * (w * w) := by grind
  omega
