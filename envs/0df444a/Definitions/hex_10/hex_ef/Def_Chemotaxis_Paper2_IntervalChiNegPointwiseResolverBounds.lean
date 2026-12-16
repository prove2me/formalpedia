-- Prove2me | Definitions.hex_10.hex_ef.Def_Chemotaxis_Paper2_IntervalChiNegPointwiseResolverBounds
-- name    : Chemotaxis_Paper2_IntervalChiNegPointwiseResolverBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:09:52.951656+00:00
-- url     : https://prove2.me/theorems/10efa684-651c-5cbf-9b73-9d0831c5cb08
-- title:
--   Closed-interval elliptic characterization of the signal
-- statement:
--   For a classical solution on the unit interval up to time $T$, at every $0<t<T$ the signal agrees pointwise on the entire closed interval with the homogeneous Neumann elliptic resolvent applied to the density source.
--
--   $$
--   v(t,x)=\bigl[(\mu-\partial_x^2)_{\mathrm N}^{-1}(\nu u(t,\cdot)^\gamma)\bigr](x),\qquad x\in[0,1].
--   $$
--
--   Here the resolvent is for zero first spatial derivative at both endpoints. The identity identifies the classical signal with the resolvent representative at the endpoints as well as in the interior, with no additional hypothesis beyond the classical solution and the stated time restriction.
-- source:
--   Chemotaxis/Paper2/IntervalChiNegPointwiseResolverBounds.lean, lines 78-128, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_81.hex_03.Def_Chemotaxis_PDE_Interval_IntervalResolverSpatialC2
import Definitions.hex_ce.hex_fe.Def_Chemotaxis_Paper2_IntervalDomainL2StaticVDifference
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set
open scoped BigOperators Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalChiNegH1PhysicalResolverSupBounds
/-- The holds interior elliptic characterization extends to the closed
interval by continuity of the resolver series and of the clamped lift
representative of `v`. -/
theorem solution_v_eq_resolver_pointwise_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ x : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalNeumannResolverR p (u τ) (⟨x, hx⟩ : intervalDomainPoint) =
      intervalDomainLift (v τ) x := by
  classical
  set R : ℝ → ℝ := fun y : ℝ =>
    ∑' k : ℕ, (intervalNeumannResolverCoeff p (u τ) k).re *
      Chemotaxis.CosineSpectrum.cosineMode k y
    with hRdef
  set V : ℝ → ℝ := liftRepr (v τ) with hVdef
  have hRcont : Continuous R := by
    have hdecay := sourceCoeffQuadraticDecay_of_solution hsol hτ
    simpa [R] using
      (Chemotaxis.IntervalResolverSpatialC2.resolverR_contDiff_two
        (p := p) (u := u τ) hdecay).continuous
  have hVcont : Continuous V := by
    have hcontV : ContinuousOn (intervalDomainLift (v τ)) (Set.Icc (0 : ℝ) 1) :=
      ((hsol.regularity.2.2.2.2.1 τ hτ).2.1).continuousOn
    simpa [V] using liftRepr_continuous hcontV
  have heq : Set.EqOn R V (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    have hrv :=
      solution_v_eq_resolver_pointwise_of_solution_interior
        (p := p) (T := T) (u := u) (v := v) hsol hτ hy
    have hR_apply :
        intervalNeumannResolverR p (u τ)
            (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) = R y := by
      simpa [R] using
        (Chemotaxis.IntervalResolverSpatialC2.resolverR_eq_cosineSeries
          (p := p) (u := u τ)
          (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint))
    have hV_apply : V y = intervalDomainLift (v τ) y := by
      simpa [V] using liftRepr_eq_on_Icc (Set.Ioo_subset_Icc_self hy)
    exact hR_apply.symm.trans (hrv.trans hV_apply.symm)
  have hclos := heq.closure hRcont hVcont
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hclos
  have hR_apply :
      intervalNeumannResolverR p (u τ) (⟨x, hx⟩ : intervalDomainPoint) = R x := by
    simpa [R] using
      (Chemotaxis.IntervalResolverSpatialC2.resolverR_eq_cosineSeries
        (p := p) (u := u τ) (⟨x, hx⟩ : intervalDomainPoint))
  have hV_apply : V x = intervalDomainLift (v τ) x := by
    simpa [V] using liftRepr_eq_on_Icc hx
  exact hR_apply.symm.trans ((hclos hx).trans hV_apply)
end Chemotaxis.Paper2.IntervalChiNegH1PhysicalResolverSupBounds
end
end


