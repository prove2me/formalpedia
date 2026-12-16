-- Prove2me | Definitions.hex_bc.hex_54.Def_Chemotaxis_Paper2_IntervalHeatGradient
-- name    : Chemotaxis_Paper2_IntervalHeatGradient
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:06:25.904568+00:00
-- url     : https://prove2.me/theorems/bc540de3-84b3-52da-8ec3-321c71214692
-- title:
--   Uniform Neumann heat-gradient smoothing
-- statement:
--   Let $S(t)$ be the Neumann heat semigroup on $[0,1]$ given for $t>0$ by $S(t)g(x)=\int_0^1K(t,x,y)g(y)\,dy$. The gradient smoothing constant is the nonnegative number $1/\sqrt{\pi}$. For bounded measurable data with $|g(y)|\le C_g$, the spatial gradient satisfies, uniformly in $x$,
--   $$
--   |\partial_x(S(t)g)(x)|\le\frac{C_g}{\sqrt{\pi}}\,t^{-1/2},\qquad t>0.
--   $$
--
--   This estimate bounds one spatial derivative of the full heat evolution in the sup norm and quantifies its short-time growth.
-- source:
--   Chemotaxis/Paper2/IntervalHeatGradient.lean, lines 65-96, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f2.hex_3f.Def_Chemotaxis_PDE_Interval_IntervalFullKernelGradientLinfty
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
namespace Chemotaxis.Paper2
/-- The interval-Neumann heat semigroup `S(t)` on `[0,1]`: the method-of-images
Neumann propagator `S(t) g (x) = ∫₀¹ K(t,x,y) g(y) dy`.  An abbreviation for the
committed full propagator `intervalFullSemigroupOperator`, exposed under the
`S`-name the Paper2 mild-solution / contraction layer uses. -/
noncomputable abbrev intervalNeumannHeatSemigroup (t : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator t g x
/-- The interval-Neumann heat-gradient smoothing constant `C∇ = 1/√π`. -/
noncomputable abbrev gradSmoothingConst : ℝ := heatGradientLinftyLinftyConstant
theorem gradSmoothingConst_nonneg : 0 ≤ gradSmoothingConst :=
  heatGradientLinftyLinftyConstant_nonneg
/-- **Brick 1 — interval-Neumann heat-gradient smoothing bound (`L∞ → L∞`,
`t^(−1/2)`).**

For `t > 0` and bounded measurable data `g` (`|g| ≤ Cg`), the spatial gradient of
the Neumann heat semigroup obeys, **uniformly in `x`**,

  `|∂ₓ S(t) g (x)| ≤ C∇ · t^(−1/2) · Cg`,   `C∇ = 1/√π`.

Taking `Cg = ‖g‖∞` this is exactly the sup-norm smoothing estimate
`‖∂ₓ S(t) g‖∞ ≤ C∇ · t^(−1/2) · ‖g‖∞`.  Proved CLEAN via the Gaussian-kernel `L¹`
route (giving the genuine `t^(−1/2)`); re-exported here from the committed
`intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t`. -/
theorem intervalNeumann_heat_gradient_bound {t : ℝ} (ht : 0 < t)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (intervalMeasure 1))
    {Cg : ℝ} (hg : ∀ y, |g y| ≤ Cg) (x : ℝ) :
    |deriv (fun z : ℝ => intervalNeumannHeatSemigroup t g z) x|
      ≤ gradSmoothingConst * t ^ (-(1 / 2) : ℝ) * Cg :=
  Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t
    ht hg_meas hg x
end Chemotaxis.Paper2
end


