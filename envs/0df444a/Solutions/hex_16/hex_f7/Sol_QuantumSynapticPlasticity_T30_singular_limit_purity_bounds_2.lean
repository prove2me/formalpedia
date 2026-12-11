-- Prove2me | solution 2 for QuantumSynapticPlasticity.T30_singular_limit_purity_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:20:26.084011+00:00
-- url     : https://prove2.me/submissions/c4879a22-b9f8-4066-9599-1c337eaf98f0

import Theorems.hex_25.hex_3d.Thm_QuantumSynapticPlasticity_T09_working_memory_oscillation_pos
import Theorems.hex_cb.hex_e9.Thm_QuantumSynapticPlasticity_mul_pos_int

open QuantumSynapticPlasticity

theorem solution (a w : Int) (ha : 0 < a) (hpt : a < 2 * w) :
    4 * (w * w) < 4 * (w * w) + a * a ∧ 4 * (w * w) + a * a < 8 * (w * w) := by
  have ha2 : 0 < a * a := mul_pos_int ha ha
  have hgap := T09_working_memory_oscillation_pos a w ha hpt
  refine ⟨by omega, by omega⟩
