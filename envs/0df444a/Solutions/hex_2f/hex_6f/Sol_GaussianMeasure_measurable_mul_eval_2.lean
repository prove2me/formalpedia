-- Prove2me | solution 2 for GaussianMeasure.measurable_mul_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:38.857137+00:00
-- url     : https://prove2.me/submissions/0d6ae57f-c571-4e14-a62d-9073ebb389ce

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
theorem solution (a : Fin n → ℝ) (i : Fin n) :
    Measurable (fun w : Fin n → ℝ => a i * w i) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
