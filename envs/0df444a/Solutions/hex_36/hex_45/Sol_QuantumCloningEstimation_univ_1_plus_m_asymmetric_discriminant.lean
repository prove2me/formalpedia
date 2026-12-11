-- Prove2me | solution 1 for QuantumCloningEstimation.univ_1_plus_m_asymmetric_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:12:39.823504+00:00
-- url     : https://prove2.me/submissions/abec4682-9a95-4ad0-9a11-22fea645763f

import Theorems.hex_8b.hex_06.Thm_QuantumCloningEstimation_mul_pos_int
import Theorems.hex_7e.hex_8a.Thm_QuantumCloningEstimation_sq_nonneg_int

open QuantumCloningEstimation

theorem solution (d m w : Int)
    (hm : 1 ≤ m) (hw : 0 < w) :
    let a := d * w - (d + m - 1)
    0 < a * a + 4 * m * w ∧
    (d * w + d + m - 1) * (d * w + d + m - 1) - 4 * (d - 1) * (d + m) * w
      = a * a + 4 * m * w := by
  dsimp only
  have hsq := sq_nonneg_int (d * w - (d + m - 1))
  have hmw : 0 < 4 * m * w := mul_pos_int (by omega) hw
  exact ⟨by omega, by grind⟩
