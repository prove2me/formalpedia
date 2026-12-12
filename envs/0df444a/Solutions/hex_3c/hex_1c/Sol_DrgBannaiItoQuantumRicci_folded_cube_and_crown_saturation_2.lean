-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.folded_cube_and_crown_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:28:14.706264+00:00
-- url     : https://prove2.me/submissions/9720a5e3-ed0a-46aa-805a-956b03b17ff0

import Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge

open DrgBannaiItoQuantumRicci

theorem solution (n v : Int) (hn : n ≥ 4) (hv : v ≥ 8) :
    -- Folded cube c2 = 2 (n >= 5) or c2 = 4 (n = 4): f(0) >= 1 > 1/v
    (4 * 2 < (2 * n * 2 - 4 * n + 8) * v) ∧
    -- Crown graph: v = 2n, k = n - 1, c2 = n - 2 >= 2
    (4 * (n - 2) < (2 * (n - 1) * (n - 2) - 4 * (n - 1) + 4 * (n - 2)) * (2 * n)) := by
  have h1 : (2 * (n - 1) * (n - 2) - 4 * (n - 1) + 4 * (n - 2)) ≥ 4 * (n - 2) := by
    have hprod : 2 * (n - 1) * (n - 4) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have heq : 2 * (n - 1) * (n - 2) - 4 * (n - 1) + 4 * (n - 2) - 4 * (n - 2)
               = 2 * (n - 1) * (n - 4) := by grind
    omega
  have h2 : (2 * (n - 1) * (n - 2) - 4 * (n - 1) + 4 * (n - 2)) * (2 * n) ≥ (4 * (n - 2)) * 8 :=
    mul_ge_mul_of_ge h1 (by omega : 2 * n ≥ 8) (by omega) (by omega)
  omega
