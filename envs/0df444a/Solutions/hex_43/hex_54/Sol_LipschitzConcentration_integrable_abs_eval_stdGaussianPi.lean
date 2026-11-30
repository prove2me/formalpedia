-- Prove2me | solution 1 for LipschitzConcentration.integrable_abs_eval_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:52:38.257753+00:00
-- url     : https://prove2.me/submissions/3dd7af00-b30c-4289-95e9-b71246ab6e71

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Theorems.hex_75.hex_e1.Thm_GaussianMeasure_integrable_eval_stdGaussianPi


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
open LipschitzConcentration
variable {n : ℕ}
namespace LipschitzConcentration
theorem _root_.solution (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => |w i|) (GaussianMeasure.stdGaussianPi n) := by
  exact (GaussianMeasure.integrable_eval_stdGaussianPi i).abs
end LipschitzConcentration
