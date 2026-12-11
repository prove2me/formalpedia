-- Prove2me | solution 2 for QuantumSynapticPlasticity.T36_bloch_boundary_escape
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:22:00.967126+00:00
-- url     : https://prove2.me/submissions/34ab7181-9b23-4b9c-bd0d-275eb3691ccd

import Theorems.hex_60.hex_6b.Thm_QuantumSynapticPlasticity_sq_pos_of_ne_zero

open QuantumSynapticPlasticity

theorem solution (w : Int) (hw : w ≠ 0) :
    0 < (-(w * 1)) * (-(w * 1)) ∧ 0 < (-(w * (-1))) * (-(w * (-1))) := by
  have h1 : (-(w * 1)) * (-(w * 1)) = w * w := by rw [Int.mul_one, Int.neg_mul_neg]
  have h2 : (-(w * (-1))) * (-(w * (-1))) = w * w := by
    have s : -(w * (-1)) = w := by omega
    rw [s]
  have hp : 0 < w * w := sq_pos_of_ne_zero w hw
  refine ⟨by omega, by omega⟩
