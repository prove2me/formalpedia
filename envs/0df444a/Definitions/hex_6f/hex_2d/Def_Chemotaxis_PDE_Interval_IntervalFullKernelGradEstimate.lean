-- Prove2me | Definitions.hex_6f.hex_2d.Def_Chemotaxis_PDE_Interval_IntervalFullKernelGradEstimate
-- name    : Chemotaxis_PDE_Interval_IntervalFullKernelGradEstimate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:06:25.791965+00:00
-- url     : https://prove2.me/theorems/6f2d3fde-c86f-5982-a9c1-efe9f4815d79
-- title:
--   Gradient estimate for a single Neumann Duhamel time slice
-- statement:
--   Let $0\le s<t$ and let $F$ be integrable with respect to Lebesgue measure restricted to $[0,1]$. For a slice profile with pointwise amplitude bound $C_F$, the derivative of the full Neumann heat propagator at elapsed time $t-s$ has the pointwise envelope
--   $$
--   \left|\partial_x(S_{t-s}F)(x)\right|\le \frac{C_F}{\sqrt{\pi}}(t-s)^{-1/2}.
--   $$
--
--   This auxiliary estimate supplies the spatial gradient bound for a single Duhamel slice before integration in $s$. The time factor is integrable near $s=t$.
-- source:
--   Chemotaxis/PDE/Interval/IntervalFullKernelGradEstimate.lean, lines 26-42, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
open scoped Topology
namespace Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomain
/-- **Per-slice full-kernel gradient bound.**  At each interior time slice the
full-Neumann-kernel propagator derivative obeys the `(t−s)^{−1/2}` envelope
(`intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t`, T1). -/
theorem intervalFullCoupledDuhamel_grad_integrand_pointwise_bound
    {t s : ℝ} (hs0 : 0 ≤ s) (hst : s < t)
    {F : ℝ → ℝ}
    (hF_int : MeasureTheory.Integrable F (intervalMeasure 1))
    {C_source : ℝ} (hC_source_nn : 0 ≤ C_source)
    (hF_sup : ∀ y : ℝ, |F y| ≤ C_source) (x : ℝ) :
    |deriv (fun z : ℝ => intervalFullSemigroupOperator (t - s) F z) x| ≤
      Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
        * (t - s) ^ (-(1 / 2) : ℝ) * C_source := by
  have _ := hC_source_nn
  have _ := hs0
  have htmS_pos : 0 < t - s := sub_pos.mpr hst
  exact intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t
    (t := t - s) htmS_pos (f := F) hF_int.aestronglyMeasurable (Cf := C_source) hF_sup x
end Chemotaxis.IntervalNeumannFullKernel
end


