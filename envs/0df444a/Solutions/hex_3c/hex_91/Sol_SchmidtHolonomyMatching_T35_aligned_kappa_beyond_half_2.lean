-- Prove2me | solution 2 for SchmidtHolonomyMatching.T35_aligned_kappa_beyond_half
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:40:37.56429+00:00
-- url     : https://prove2.me/submissions/08c95b3c-f5bb-4b6b-b52a-afde690ff6b8

theorem solution (p q W nu : Int)
    (_hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q) (_hW : 0 ≤ W) (_hnu : 0 ≤ nu) :
    q * (p * W + (q - p) * nu) ≤ (2 * q - p) * (p * W) ∨
    q * (p * W + (q - p) * nu) ≤ (2 * q - p) * (q * nu) := by
  rcases Int.le_total (q * nu) (p * W) with h | h
  · left
    have hmul : 0 ≤ (q - p) * (p * W - q * nu) := Int.mul_nonneg (by omega) (by omega)
    have hid :
        (2 * q - p) * (p * W) - q * (p * W + (q - p) * nu)
        = (q - p) * (p * W - q * nu) := by
      simp only [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
      have c1 : q * (p * nu) = p * (q * nu) := Int.mul_left_comm q p nu
      rw [c1]
      omega
    omega
  · right
    have hmul : 0 ≤ q * (q * nu - p * W) := Int.mul_nonneg (by omega) (by omega)
    have hid :
        (2 * q - p) * (q * nu) - q * (p * W + (q - p) * nu)
        = q * (q * nu - p * W) := by
      simp only [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
      have c1 : q * (p * nu) = p * (q * nu) := Int.mul_left_comm q p nu
      rw [c1]
      omega
    omega
