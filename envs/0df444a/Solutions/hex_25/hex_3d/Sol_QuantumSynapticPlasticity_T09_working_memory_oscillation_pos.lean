-- Prove2me | solution 1 for QuantumSynapticPlasticity.T09_working_memory_oscillation_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:48:46.726377+00:00
-- url     : https://prove2.me/submissions/5440dae7-e9cf-4f8d-8672-1832a93e4532

import Theorems.hex_6b.hex_43.Thm_QuantumSynapticPlasticity_T07_pt_exceptional_point_condition
import Theorems.hex_cb.hex_e9.Thm_QuantumSynapticPlasticity_mul_pos_int

open QuantumSynapticPlasticity

theorem solution (a w : Int) (ha : 0 < a) (hpt : a < 2 * w) :
    0 < 4 * (w * w) - a * a := by
  have h := T07_pt_exceptional_point_condition a w
  have hp : 0 < (2 * w - a) * (a + 2 * w) := mul_pos_int (by omega) (by omega)
  have hneg : (2 * w - a) * (a + 2 * w) = -(a - 2 * w) * (a + 2 * w) := by
    have s : 2 * w - a = -(a - 2 * w) := by omega
    rw [s]
  rw [Int.neg_mul] at hneg
  omega
