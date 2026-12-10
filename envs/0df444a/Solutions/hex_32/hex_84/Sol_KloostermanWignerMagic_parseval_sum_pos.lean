-- Prove2me | solution 1 for KloostermanWignerMagic.parseval_sum_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:42:52.215926+00:00
-- url     : https://prove2.me/submissions/9face3ad-af28-4355-b68e-bda1ff4c14a1

theorem solution (p : Int) (hp : 3 ≤ p) :
    0 < p * p - 2 * p - 1 := by
  have hid : p * p - 2 * p - 1 = (p - 3) * (p + 1) + 2 := by grind
  rw [hid]
  have h1 : 0 ≤ (p - 3) * (p + 1) := Int.mul_nonneg (by omega) (by omega)
  omega
