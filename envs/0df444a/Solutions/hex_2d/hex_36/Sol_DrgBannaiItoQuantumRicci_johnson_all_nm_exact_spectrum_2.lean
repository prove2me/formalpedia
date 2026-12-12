-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.johnson_all_nm_exact_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:08:48.844345+00:00
-- url     : https://prove2.me/submissions/dec4ee82-16fb-4b90-b9da-aae1b4aa081f

import Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge

open DrgBannaiItoQuantumRicci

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
  have hrv : r * v ≥ 12 := mul_ge_mul_of_ge hr hv (by omega) (by omega)
  have hmv : m * v ≥ 12 := mul_ge_mul_of_ge hm hv (by omega) (by omega)
  have hmrv : (m * r) * v ≥ 24 := mul_ge_mul_of_ge (mul_ge_mul_of_ge hm hr (by omega) (by omega)) hv (by omega) (by omega)
  refine ⟨by grind, by grind, by grind, ?_, ?_, ?_⟩
  · have heq : (4 * ((m - 2) * (m - 2) - (m + r - 2) * (m - 2)) + (2 * (m * r) + (m + r - 2)) * 4
                 - 4 * (m * r) + 4 * 4) * v - ((m + r - 2) * v + 4) * 4
                 = 8 * (r * v) + 16 * v - 16 := by grind
    omega
  · have heq : (4 * ((r - 2) * (r - 2) - (m + r - 2) * (r - 2)) + (2 * (m * r) + (m + r - 2)) * 4
                 - 4 * (m * r) + 4 * 4) * v - ((m + r - 2) * v + 4) * 4
                 = 8 * (m * v) + 16 * v - 16 := by grind
    omega
  · have heq : (4 * ((-2) * (-2) - (m + r - 2) * (-2)) + (2 * (m * r) + (m + r - 2)) * 4
                 - 4 * (m * r) + 4 * 4) * v - ((m + r - 2) * v + 4) * 4
                 = 4 * ((m * r) * v) + 8 * (m * v) + 8 * (r * v) + 16 * v - 16 := by grind
    omega
