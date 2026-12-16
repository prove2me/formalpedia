-- Prove2me | Definitions.hex_d7.hex_23.Def_Chemotaxis_Paper2_IntervalDuhamelSpatialLeibniz
-- name    : Chemotaxis_Paper2_IntervalDuhamelSpatialLeibniz
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:30:18.127121+00:00
-- url     : https://prove2.me/theorems/d7237523-5604-5c6e-a078-927441a0ca9b
-- title:
--   Spatial differentiation of the Neumann Duhamel integral
-- statement:
--   Fix $t>0$ and let $F$ be a jointly measurable real source on $\mathbb R^2$ such that $F(s,\cdot)$ is integrable on $[0,1]$ for every $s\in\mathbb R$. Suppose there is a constant $C\ge 0$ such that $|F(s,y)|\le C$ for every $s,y\in\mathbb R$. For the heat operator $S$ with homogeneous Neumann boundary conditions on the unit interval, the spatial derivative of the full Duhamel term is given by
--
--   $$\frac{d}{dx}\left[\int_0^t (S(t-s)F(s,\cdot))(x)\,ds\right]=\int_0^t \partial_x(S(t-s)F(s,\cdot))(x)\,ds.$$
--
--   This rule identifies the ordinary spatial derivative of the source contribution with the time integral of the spatially differentiated heat output.
-- source:
--   Chemotaxis/Paper2/IntervalDuhamelSpatialLeibniz.lean, lines 73-118, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_52.hex_a6.Def_Chemotaxis_PDE_Interval_IntervalFullKernelLeibniz
import Definitions.hex_ed.hex_cf.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSDependentMeasurable
import Definitions.hex_92.hex_89.Def_Chemotaxis_PDE_Interval_IntervalGradDuhamelBound
import Mathlib.Analysis.Asymptotics.Defs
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
import Mathlib.Analysis.Normed.Group.Tannery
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
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure
  intervalMeasure_integrable_of_abs_bound)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalFullCoupledDuhamel_grad_integral_hasDerivAt
  intervalFullSemigroupOperator_s_dependent_aestronglyMeasurable_x
  intervalFullSemigroupOperator_s_dependent_deriv_aestronglyMeasurable_xZero)
noncomputable section
namespace Chemotaxis.IntervalDuhamelSpatialLeibniz
/-- **`intervalFullDuhamel_hasDerivAt_fst`.**  The full-Duhamel spatial Leibniz
rule: differentiation under the time-integral sign for the source term. -/
theorem intervalFullDuhamel_hasDerivAt_fst
    {t : ℝ} (ht : 0 < t)
    {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    {C_source : ℝ} (hC_source_nn : 0 ≤ C_source)
    (hF_sup : ∀ s y, |F s y| ≤ C_source)
    (x₀ : ℝ) :
    HasDerivAt
      (fun x : ℝ => ∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s) (F s) x)
      (∫ s in (0 : ℝ)..t,
        deriv (fun z : ℝ => intervalFullSemigroupOperator (t - s) (F s) z) x₀)
      x₀ := by
  -- joint `AEStronglyMeasurable` of `uncurry F` on the restricted product measure.
  have hF_ae : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0:ℝ) t)).prod (intervalMeasure 1)) :=
    hF_meas.aestronglyMeasurable
  -- value `s`-integrand `AEStronglyMeasurable` at each spatial point.
  have hFmeas : ∀ x : ℝ, AEStronglyMeasurable
      (fun s : ℝ => intervalFullSemigroupOperator (t - s) (F s) x)
      (volume.restrict (Set.uIoc (0:ℝ) t)) := fun x =>
    intervalFullSemigroupOperator_s_dependent_aestronglyMeasurable_x ht hF_ae x
  -- derivative `s`-integrand `AEStronglyMeasurable` at `x₀`.
  have hF'meas : AEStronglyMeasurable
      (fun s : ℝ =>
        deriv (fun z : ℝ => intervalFullSemigroupOperator (t - s) (F s) z) x₀)
      (volume.restrict (Set.uIoc (0:ℝ) t)) :=
    intervalFullSemigroupOperator_s_dependent_deriv_aestronglyMeasurable_xZero
      ht hF_ae hF_int hF_sup x₀
  -- the parabolic √-envelope `Cgrad·C·(t−s)^(−1/2)` is interval-integrable on `[0,t]`.
  have hDom_int : IntervalIntegrable
      (fun s : ℝ =>
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * C_source * (t - s) ^ (-(1/2 : ℝ))) volume (0:ℝ) t := by
    rw [show (fun s : ℝ =>
          Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * C_source * (t - s) ^ (-(1/2 : ℝ)))
        = (fun s : ℝ =>
          (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * C_source) * (t - s) ^ (-(1/2 : ℝ))) from by funext s; ring]
    exact (Chemotaxis.IntervalGradDuhamelBound.intervalIntegrable_sub_rpow_neg_half t).const_mul _
  exact intervalFullCoupledDuhamel_grad_integral_hasDerivAt ht hF_int hC_source_nn hF_sup
    x₀ hFmeas hF'meas hDom_int
end Chemotaxis.IntervalDuhamelSpatialLeibniz
end
end


