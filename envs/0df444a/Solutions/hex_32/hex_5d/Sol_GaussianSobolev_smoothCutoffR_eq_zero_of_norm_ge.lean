-- Prove2me | solution 1 for GaussianSobolev.smoothCutoffR_eq_zero_of_norm_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:55.595979+00:00
-- url     : https://prove2.me/submissions/be933ca4-2892-4777-9e2c-f872023ff8f3

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Theorems.hex_0f.hex_cc.Thm_GaussianSobolev_smoothCutoff_eq_zero_of_ge

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {R : ℝ} (hR : 0 < R) {x : E n}
    (hx : 2 * R ≤ ‖x‖) : smoothCutoffR R x = 0 := by
  unfold smoothCutoffR
  apply smoothCutoff_eq_zero_of_ge
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hR.le)]
  calc 2 = 2 * R / R := by field_simp
    _ ≤ ‖x‖ / R := div_le_div_of_nonneg_right hx hR.le
end GaussianSobolev
