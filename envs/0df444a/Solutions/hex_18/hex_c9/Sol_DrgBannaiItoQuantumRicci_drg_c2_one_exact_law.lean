-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.drg_c2_one_exact_law
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:01:15.624423+00:00
-- url     : https://prove2.me/submissions/8f217cfb-605e-4410-802d-a21b47645fd5


theorem solution (v k a1 : Int) (hv : v ≥ 5) (hk : k ≥ 2) (ha : a1 ≥ 0) :
    let f_a1_4 := 4 * (a1 * a1 - a1 * a1) + (2 * k + a1) - 4 * k + 4
    let f_m1_4 := 4 * ((-1) * (-1) - a1 * (-1)) + (2 * k + a1) - 4 * k + 4
    f_a1_4 = 4 - 2 * k + a1 ∧
    f_a1_4 < f_m1_4 ∧
    f_a1_4 * v < a1 * v + 4 ∧
    f_a1_4 < 2 * k + a1 := by
  dsimp only
  have h1 : 2 * v ≤ k * v := Int.mul_le_mul_of_nonneg_right hk (by omega)
  refine ⟨by grind, by grind, by grind, by omega⟩
