-- Prove2me | solution 1 for LipschitzConcentration.lipschitz_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:43.281123+00:00
-- url     : https://prove2.me/submissions/3880ad42-0199-4ed6-a068-c56643ff9b6c

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
open LipschitzConcentration
variable {n : ℕ}
namespace LipschitzConcentration
theorem _root_.solution (f : (Fin n → ℝ) → ℝ) (L : ℝ)
    (hf : LipschitzWith (Real.toNNReal L) f) :
    Measurable f :=
  hf.continuous.measurable
end LipschitzConcentration
