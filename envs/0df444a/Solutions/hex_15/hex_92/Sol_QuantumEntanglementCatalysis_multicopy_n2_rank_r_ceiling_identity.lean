-- Prove2me | solution 1 for QuantumEntanglementCatalysis.multicopy_n2_rank_r_ceiling_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:34:11.588093+00:00
-- url     : https://prove2.me/submissions/5a0bafe0-3893-4d9b-b815-76463fa9b08e

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int

open QuantumEntanglementCatalysis

theorem solution (r a b : Int)
    (hr : 2 ≤ r) (ha : 0 < a) (hab : a ≤ b) :
    (r * b) * (r * b) - (r * b - (r - 1) * a) * (r * b - (r - 1) * a)
      = (r - 1) * a * (2 * r * b - (r - 1) * a) ∧
    (2 * (r + 1) * b - r * a) * (r + 1) - (2 * r * b - (r - 1) * a) * (r + 2)
      = 2 * (b - a) ∧
    0 ≤ 2 * (b - a) ∧
    0 < (r - 1) * a := by
  have hpos : 0 < (r - 1) * a := mul_pos_int (by omega) ha
  exact ⟨by grind, by grind, by omega, hpos⟩
