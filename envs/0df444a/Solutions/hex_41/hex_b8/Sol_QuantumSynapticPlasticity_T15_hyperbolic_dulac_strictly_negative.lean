-- Prove2me | solution 1 for QuantumSynapticPlasticity.T15_hyperbolic_dulac_strictly_negative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:49:53.122522+00:00
-- url     : https://prove2.me/submissions/09d034f1-4dde-411c-9a2c-2fa4f5c7fd14

import Theorems.hex_cb.hex_e9.Thm_QuantumSynapticPlasticity_mul_pos_int
import Theorems.hex_55.hex_f9.Thm_QuantumSynapticPlasticity_sq_nonneg

open QuantumSynapticPlasticity

theorem solution (gp y D : Int) (hgp : 0 < gp) (hD : 0 < D) :
    (-2) * gp * (D + 3 * (y * y)) < 0 := by
  have hy2 : 0 ≤ y * y := sq_nonneg y
  have hpos : 0 < gp * (D + 3 * (y * y)) := mul_pos_int hgp (by omega)
  have h2 : (-2) * gp * (D + 3 * (y * y)) = -(2 * (gp * (D + 3 * (y * y)))) := by
    rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc]
  omega
