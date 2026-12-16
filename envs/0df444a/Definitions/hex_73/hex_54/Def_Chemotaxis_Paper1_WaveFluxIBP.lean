-- Prove2me | Definitions.hex_73.hex_54.Def_Chemotaxis_Paper1_WaveFluxIBP
-- name    : Chemotaxis_Paper1_WaveFluxIBP
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:40.309273+00:00
-- url     : https://prove2.me/theorems/7354c3c5-5da5-524e-8af1-0ce6b9ba2398
-- title:
--   Continuity of the whole-line Green kernel
-- statement:
--   The Green kernel $K_\lambda$ is continuous on all of $\mathbb R$ for real $c$ and $\lambda$. The two exponential branches have the same value at their junction.
--   $$
--   \lim_{z\to0^-}K_\lambda(z)=K_\lambda(0)=\lim_{z\to0^+}K_\lambda(z)=\delta^{-1}.
--   $$
--
--   This auxiliary fact records that the kernel itself has no jump at the origin.
-- source:
--   Chemotaxis/Paper1/WaveFluxIBP.lean, lines 35-45, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d3.hex_d5.Def_Chemotaxis_Paper1_WaveAuxMap
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- The Green kernel is continuous on all of `ℝ` (the two exponential branches
agree at the kink `z = 0`, common value `1/δ`). -/
theorem greenKernel_continuous : Continuous (greenKernel c lam) := by
  unfold greenKernel
  refine Continuous.if_le (g := fun _ : ℝ => (0 : ℝ)) ?_ ?_ continuous_id continuous_const ?_
  · exact continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))
  · exact continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))
  · intro a ha
    simp only [ha, mul_zero, Real.exp_zero, mul_one]
end Chemotaxis.Paper1
end
end


