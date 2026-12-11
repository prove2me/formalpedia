-- Prove2me | solution 1 for QuantumEntanglementCatalysis.correlated_catalysis_c1_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:33:20.601018+00:00
-- url     : https://prove2.me/submissions/e08dd8ab-e9a6-4300-9247-bebe3101a77b

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int

open QuantumEntanglementCatalysis

theorem solution (k D p1 q1 c1 : Int)
    (hk : 1 ≤ k) (hD : 0 < D) (hpq : q1 < p1) (hc1 : D ≤ k * c1) :
    2 * (p1 - q1) * D ≤ k * (2 * (p1 - q1) * c1) ∧
    4 * (p1 - q1) * D ≤ k * (4 * (p1 - q1) * c1) ∧
    0 < k * (2 * (p1 - q1) * D) := by
  have hgap : 0 < p1 - q1 := by omega
  have h1 : 0 ≤ (p1 - q1) * (k * c1 - D) := Int.mul_nonneg (by omega) (by omega)
  have h2 : k * (2 * (p1 - q1) * c1) - 2 * (p1 - q1) * D = 2 * ((p1 - q1) * (k * c1 - D)) := by grind
  have h4 : k * (4 * (p1 - q1) * c1) - 4 * (p1 - q1) * D = 4 * ((p1 - q1) * (k * c1 - D)) := by grind
  have hpos : 0 < k * (2 * (p1 - q1) * D) := mul_pos_int (by omega) (mul_pos_int (by omega) hD)
  exact ⟨by omega, by omega, hpos⟩
