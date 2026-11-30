-- Prove2me | solution 1 for LipschitzConcentration.lipschitz_integrable_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:53:51.503709+00:00
-- url     : https://prove2.me/submissions/91c4d249-fcf4-4749-916f-a1d6a855e9ba

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Theorems.hex_e1.hex_2f.Thm_LipschitzConcentration_lipschitz_linear_growth
import Theorems.hex_60.hex_e6.Thm_LipschitzConcentration_norm_integrable_stdGaussianPi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
open LipschitzConcentration
variable {n : ℕ}
namespace LipschitzConcentration
theorem _root_.solution (f : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : LipschitzWith (Real.toNNReal L) f) :
    Integrable f (GaussianMeasure.stdGaussianPi n) := by
  -- Use linear growth: |f(w)| ≤ |f(0)| + L‖w‖
  have h_bound : ∀ w, |f w| ≤ |f 0| + L * ‖w‖ := fun w => lipschitz_linear_growth f L hL hf w
  -- g(w) = |f(0)| + L * ‖w‖ is integrable and bounds |f|
  let g : (Fin n → ℝ) → ℝ := fun w => |f 0| + L * ‖w‖
  have hg_int : Integrable g (GaussianMeasure.stdGaussianPi n) :=
    (integrable_const (|f 0|)).add (norm_integrable_stdGaussianPi.const_mul L)
  apply Integrable.mono' hg_int hf.continuous.aestronglyMeasurable
  filter_upwards with w
  simp only [Real.norm_eq_abs]
  exact h_bound w
end LipschitzConcentration
