-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.johnson_all_nm_exact_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:01:53.214844+00:00
-- url     : https://prove2.me/submissions/87b0ed19-90d4-4f9f-b221-c04b420feddc


theorem solution (m r v : Int) (hm : m ≥ 2) (hr : r ≥ 2) (hv : v ≥ 6) :
    let k := m * r
    let a1 := m + r - 2
    let c2 := (4 : Int)
    let f16 (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f16 (m - 2) = 4 * a1 + 8 * r + 16 ∧
    f16 (r - 2) = 4 * a1 + 8 * m + 16 ∧
    f16 (-2)    = 4 * a1 + 4 * m * r + 8 * (m + r) + 16 ∧
    (a1 * v + 4) * c2 < f16 (m - 2) * v ∧
    (a1 * v + 4) * c2 < f16 (r - 2) * v ∧
    (a1 * v + 4) * c2 < f16 (-2) * v := by
  dsimp only
  have h1 : 0 ≤ r * v := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ m * v := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ m * r * v := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
