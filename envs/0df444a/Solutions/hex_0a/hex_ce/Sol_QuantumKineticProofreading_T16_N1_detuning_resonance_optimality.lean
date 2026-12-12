-- Prove2me | solution 1 for QuantumKineticProofreading.T16_N1_detuning_resonance_optimality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:39:49.38847+00:00
-- url     : https://prove2.me/submissions/dd21bd40-ab2d-405c-8f9b-8f2c1a309bf5

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos
import Theorems.hex_20.hex_d8.Thm_QuantumKineticProofreading_int_sq_pos

open QuantumKineticProofreading

theorem solution (p q dE g : Int)
    (hp : 0 < p) (hq : p < q) (hdE : dE ≠ 0) :
    dE * dE * (p * p) + (q * q) * (g * g) < (q * q) * (dE * dE + g * g) := by
  have hdiff : (q * q) * (dE * dE + g * g) - (dE * dE * (p * p) + (q * q) * (g * g)) =
      (dE * dE) * ((q - p) * (q + p)) := by
    simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm, Int.mul_comm]
    omega
  have hd2 : 0 < dE * dE := int_sq_pos hdE
  have hqp : 0 < q - p := by omega
  have hqpp : 0 < q + p := by omega
  have hpos : 0 < (dE * dE) * ((q - p) * (q + p)) := int_mul_pos hd2 (int_mul_pos hqp hqpp)
  omega
