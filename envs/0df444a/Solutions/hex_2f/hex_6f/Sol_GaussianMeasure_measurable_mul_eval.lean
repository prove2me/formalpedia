-- Prove2me | solution 1 for GaussianMeasure.measurable_mul_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:04:43.651914+00:00
-- url     : https://prove2.me/submissions/0ba3c3a1-fb20-4eb0-8a08-a02714d27ce1

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (a : Fin n → ℝ) (i : Fin n) :
    Measurable (fun w : Fin n → ℝ => a i * w i) :=
  (measurable_const_mul (a i)).comp (measurable_pi_apply i)
end GaussianMeasure
