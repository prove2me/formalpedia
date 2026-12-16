-- Prove2me | Definitions.hex_62.hex_92.Def_Chemotaxis_Paper3_IntervalDomainSignalC2Transfer
-- name    : Chemotaxis_Paper3_IntervalDomainSignalC2Transfer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:10:48.313288+00:00
-- url     : https://prove2.me/theorems/62923c1b-27be-53b3-b2b7-5e5760fd7375
-- title:
--   Regularity of Neumann-resolved signal components
-- statement:
--   This bundle introduces qualitative regularity data for a source profile $f$ on the unit interval. The data consist of weak $H^2$ regularity with homogeneous Neumann conditions and a continuous representative with summable Fourier coefficients. Auxiliary results give almost-everywhere strong measurability for the interval measure and quadratic decay of the cosine coefficients. For every $x\in(0,1)$, the gradient of the resolved value $w$ is differentiable at $x$ and satisfies
--   $$
--   (w')'(x)=\mu w(x)-f(x).
--   $$
--   The corresponding identities identify the derivatives of the linear and quadratic signal gradients with their respective Laplacian expressions. The bundle also gives continuity of the linear signal gradient under the regularity data for its source.
--
--   These results identify the interior second derivatives of the resolved signal components. The regularity data are qualitative and do not supply quantitative smallness estimates.
-- source:
--   Chemotaxis/Paper3/IntervalDomainSignalC2Transfer.lean, lines 17-91, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_20.hex_07.Def_Chemotaxis_Paper3_IntervalDomainResolvedSourceC2
import Definitions.hex_e5.hex_1d.Def_Chemotaxis_Paper3_IntervalDomainSignalStrongBounds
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
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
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
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
noncomputable section
/-- Exact regularity data supplied by a positive-time classical slice.  It is
qualitative only: the quantitative smallness estimate comes separately from
the strong norm and elliptic identity. -/
structure ResolvedSourceProfileRegularity (f : ℝ → ℝ) where
  weakH2 : IntervalWeakH2Neumann f
  representative : ℝ → ℝ
  representative_continuous : Continuous representative
  representative_fourier_summable :
    Summable (fun n : ℤ => fourierCoeff
      (Chemotaxis.IntervalCosineInversion.reflCircle representative) n)
  representative_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, representative x = f x
  coeff_eq : ∀ k, cosineCoeffs f k = cosineCoeffs representative k
theorem ResolvedSourceProfileRegularity.profile_aestronglyMeasurable
    {f : ℝ → ℝ} (H : ResolvedSourceProfileRegularity f) :
    MeasureTheory.AEStronglyMeasurable f (intervalMeasure 1) := by
  have heq : H.representative =ᵐ[intervalMeasure 1] f := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
    exact H.representative_eq x hx
  exact H.representative_continuous.aestronglyMeasurable.congr heq
noncomputable def resolvedSourceCoeffQuadraticDecay_of_profile
    {f : ℝ → ℝ} (H : ResolvedSourceProfileRegularity f) :
    ResolvedSourceCoeffQuadraticDecay (cosineCoeffs f) := by
  let hex := intervalWeakH2Neumann_cosineCoeff_quadratic_decay H.weakH2
  let C := Classical.choose hex
  exact ⟨C, (Classical.choose_spec hex).1,
    (Classical.choose_spec hex).2⟩
theorem resolvedSourceGradient_hasDerivAt_profile
    (p : CM2Params) {f : ℝ → ℝ}
    (H : ResolvedSourceProfileRegularity f)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (paper3ResolvedSourceGradient p (cosineCoeffs f))
      (p.μ * paper3ResolvedSourceValue p (cosineCoeffs f) x - f x) x := by
  let Hd := resolvedSourceCoeffQuadraticDecay_of_profile H
  have hreconstruct : paper3ResolvedSourceSourceValue (cosineCoeffs f) x = f x := by
    apply paper3ResolvedSourceSourceValue_eq_of_cosineRepresentative
      H.representative_continuous H.representative_fourier_summable
      (fun k => H.coeff_eq k) hx
    exact H.representative_eq x (Set.Ioo_subset_Icc_self hx)
  rw [← hreconstruct,
    ← paper3ResolvedSourceLaplacian_eq_elliptic p Hd x]
  exact paper3ResolvedSourceGradient_hasDerivAt_laplacian p Hd x
theorem paper3LinearSignalGradient_hasDerivAt_laplacian
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ)
    (H : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar u))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (paper3LinearSignalGradient p uStar u)
      (paper3LinearSignalLaplacian p uStar u x) x := by
  exact (resolvedSourceGradient_hasDerivAt_profile p H hx)
theorem paper3QuadraticSignalGradient_hasDerivAt_laplacian
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ)
    (H : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticRemainderProfile p uStar u))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (paper3QuadraticSignalGradient p uStar u)
      (paper3QuadraticSignalLaplacian p uStar u x) x := by
  exact (resolvedSourceGradient_hasDerivAt_profile p H hx)
theorem paper3LinearSignalGradient_continuous
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ)
    (H : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar u)) :
    Continuous (paper3LinearSignalGradient p uStar u) := by
  rw [continuous_iff_continuousAt]
  intro x
  have Hd := resolvedSourceCoeffQuadraticDecay_of_profile H
  exact (paper3ResolvedSourceGradient_hasDerivAt_laplacian p Hd x).continuousAt
end
end Chemotaxis.Paper3
end


