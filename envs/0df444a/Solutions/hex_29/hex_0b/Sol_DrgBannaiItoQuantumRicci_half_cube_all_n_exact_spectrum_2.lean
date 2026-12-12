-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.half_cube_all_n_exact_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:09:21.844096+00:00
-- url     : https://prove2.me/submissions/35a68379-7861-477a-bab9-404e9abaa92e

import Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge

open DrgBannaiItoQuantumRicci

theorem solution (n v : Int) (hn : n ≥ 4) (hv : v ≥ 8) :
    -- Clear factor 2 from k = n*(n-1)/2 by writing 2k = n*(n-1):
    -- 24*f(x) = 4*(x^2 - 2(n-2)*x) + 6*(n*(n-1) + 2(n-2)) - 2*n*(n-1) + 24
    let f24 (x : Int) := 4 * (x * x - 2 * (n - 2) * x) + 4 * n * (n - 1) + 12 * (n - 2) + 24
    f24 (n - 4) = 24 * n ∧
    f24 (-2) = 4 * (n * n + 6 * n - 4) ∧
    (12 * (n - 2) * v + 24) < 24 * n * v ∧
    -- Parabola margin numerator 24*(M + 1/v) = 4*n*(n-1) + 24 - 4*(n-2)^2 = 12*n + 8 > 24/v
    (4 * n * (n - 1) + 24 - 4 * (n - 2) * (n - 2)) * v > 24 := by
  dsimp only
  have hnv : n * v ≥ 32 := mul_ge_mul_of_ge hn hv (by omega) (by omega)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have heq : 24 * n * v - (12 * (n - 2) * v + 24) = 12 * (n * v) + 24 * v - 24 := by grind
    omega
  · have heq : (4 * n * (n - 1) + 24 - 4 * (n - 2) * (n - 2)) * v = 12 * (n * v) + 8 * v := by grind
    omega
