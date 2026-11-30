-- Prove2me | solution 1 for GaussianMeasure.iIndepFun_eval_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:16.016685+00:00
-- url     : https://prove2.me/submissions/28d909c1-93c0-4ffc-9e34-cf6655a3da5d

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution :
    iIndepFun (fun i (w : Fin n → ℝ) => w i) (stdGaussianPi n) := by
  unfold stdGaussianPi
  exact iIndepFun_pi (fun _ => measurable_id.aemeasurable)
end GaussianMeasure
