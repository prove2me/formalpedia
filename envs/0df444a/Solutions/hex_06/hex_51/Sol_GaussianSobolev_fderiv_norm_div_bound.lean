-- Prove2me | solution 1 for GaussianSobolev.fderiv_norm_div_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:11:24.719963+00:00
-- url     : https://prove2.me/submissions/757047a5-1e6c-48d7-8145-30ac5ac80966

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {R : ℝ} (hR : 0 < R) (x : E n) :
    ‖fderiv ℝ (fun y : E n => ‖y‖ / R) x‖ ≤ 1 / R := by
  -- The function ‖·‖/R is (1/R)-Lipschitz since ‖·‖ is 1-Lipschitz
  -- By norm_fderiv_le_of_lipschitz, the fderiv has norm ≤ 1/R
  have hLip : LipschitzWith ⟨1 / R, by positivity⟩ (fun y : E n => ‖y‖ / R) :=
    LipschitzWith.of_dist_le_mul fun y z => by
      have h1 : |‖y‖ - ‖z‖| ≤ ‖y - z‖ := abs_norm_sub_norm_le y z
      simp only [Real.dist_eq]
      have h2 : ‖y‖ / R - ‖z‖ / R = (‖y‖ - ‖z‖) / R := by ring
      rw [h2, abs_div, abs_of_pos hR]
      calc |‖y‖ - ‖z‖| / R ≤ ‖y - z‖ / R := div_le_div_of_nonneg_right h1 (le_of_lt hR)
        _ = 1 / R * ‖y - z‖ := by ring
        _ = 1 / R * dist y z := by rw [dist_eq_norm]
  exact norm_fderiv_le_of_lipschitz ℝ hLip
end GaussianSobolev
