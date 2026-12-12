-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.drg_c2_one_exact_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:07:42.079212+00:00
-- url     : https://prove2.me/submissions/89dd31c0-d553-463a-9fb9-5a3a829ff6a5

theorem solution (v k a1 : Int) (hv : v ≥ 5) (hk : k ≥ 2) (ha : a1 ≥ 0) :
    let f_a1_4 := 4 * (a1 * a1 - a1 * a1) + (2 * k + a1) - 4 * k + 4
    let f_m1_4 := 4 * ((-1) * (-1) - a1 * (-1)) + (2 * k + a1) - 4 * k + 4
    f_a1_4 = 4 - 2 * k + a1 ∧
    f_a1_4 < f_m1_4 ∧
    f_a1_4 * v < a1 * v + 4 ∧
    f_a1_4 < 2 * k + a1 := by
  dsimp only
  have hkv : (2 * k - 4) * v ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  refine ⟨by omega, by omega, ?_, by omega⟩
  have heq : (a1 * v + 4) - (4 * (a1 * a1 - a1 * a1) + (2 * k + a1) - 4 * k + 4) * v
               = (2 * k - 4) * v + 4 := by grind
  omega
