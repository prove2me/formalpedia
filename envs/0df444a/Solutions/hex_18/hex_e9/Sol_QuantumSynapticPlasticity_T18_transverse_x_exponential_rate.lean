-- Prove2me | solution 1 for QuantumSynapticPlasticity.T18_transverse_x_exponential_rate
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:50:38.336629+00:00
-- url     : https://prove2.me/submissions/c48cc2fe-dfa7-4aaa-8c2c-47de3e31ae8d

import Theorems.hex_98.hex_1c.Thm_QuantumSynapticPlasticity_mul_nonneg_int
import Theorems.hex_cb.hex_e9.Thm_QuantumSynapticPlasticity_mul_pos_int

open QuantumSynapticPlasticity

theorem solution (gp x2 y2 D : Int)
    (hgp : 0 < gp) (hD : 0 < D) (hx : 0 ≤ x2) (hy : 0 ≤ y2) :
    (-2) * gp * (D + x2 + y2) ≤ (-2) * gp * D ∧ (-2) * gp * D < 0 := by
  have h1 : 0 ≤ 2 * gp * (x2 + y2) := mul_nonneg_int (by omega) (by omega)
  have h2 : 0 < 2 * gp * D := mul_pos_int (by omega) hD
  have e1 : (-2) * gp * (D + x2 + y2) = -(2 * gp * D + 2 * gp * (x2 + y2)) := by
    rw [Int.neg_mul, Int.neg_mul, Int.add_assoc, Int.mul_add]
  have e2 : (-2) * gp * D = -(2 * gp * D) := by rw [Int.neg_mul, Int.neg_mul]
  refine ⟨by omega, by omega⟩
