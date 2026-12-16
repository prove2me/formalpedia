-- Prove2me | Definitions.hex_ef.hex_c0.Def_Chemotaxis_PDE_Interval_IntervalCoupledRegularityBootstrap
-- name    : Chemotaxis_PDE_Interval_IntervalCoupledRegularityBootstrap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:19:50.417283+00:00
-- url     : https://prove2.me/theorems/efc08673-5bd1-5f61-b601-2bc158e718fb
-- title:
--   Elliptic Resolution and Classical Regularity of Coupled Trajectories
-- statement:
--   The chemical concentration of a density trajectory is defined by applying the Neumann elliptic resolver $\mathcal R$ to each time slice.
--
--   $$
--   v(t,\cdot)=\mathcal R\bigl(u(t,\cdot)\bigr)
--   $$
--
--   An auxiliary regularity fact states that if a lifted density slice is $C^2$ on $[0,1]$ and strictly positive at every point of $[0,1]$, then its power source $\nu\widetilde u^\gamma$ is $C^2$ on $[0,1]$. A separate construction supplies quadratic decay data for the source cosine coefficients using closed-interval $C^2$ regularity and homogeneous one-sided derivative limits at both endpoints. The collection also defines the remaining classical conditions for a coupled Duhamel trajectory with time horizon $T$ and initial density $u_0$. These include strict positivity at every spatial point for $0<t<T$. The excerpt does not display the full list or all hypotheses of the decay construction.
--
--   The signal and source data serve the elliptic part of the regularity argument, while the remaining conditions record the parabolic regularity and trace requirements not supplied by the elliptic resolver.
-- source:
--   Chemotaxis/PDE/Interval/IntervalCoupledRegularityBootstrap.lean, lines 27-518, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_90.hex_d3.Def_Chemotaxis_Paper2_IntervalMildSourceDecay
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
open MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalMildSourceDecay
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalResolverWeakBounds
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.CosineSpectrum
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalCoupledRegularityBootstrap
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The concrete elliptic signal attached to a coupled trajectory. -/
def coupledChemicalConcentration (p : CM2Params)
    (u : ℝ → intervalDomainPoint → ℝ) :
    ℝ → intervalDomainPoint → ℝ :=
  fun t => intervalNeumannResolverR p (u t)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The power-source slice `x ↦ ν u(x)^γ` is `C²` on `[0,1]`. -/
theorem powerSource_contDiffOn_Icc
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hC2 : ContDiffOn ℝ 2 (intervalDomainLift u) (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift u x) :
    ContDiffOn ℝ 2
      (fun x : ℝ => p.ν * intervalDomainLift u x ^ p.γ)
      (Set.Icc (0 : ℝ) 1) := by
  have hpow :
      ContDiffOn ℝ 2 (fun x : ℝ => intervalDomainLift u x ^ p.γ)
        (Set.Icc (0 : ℝ) 1) :=
    hC2.rpow_const_of_ne (fun x hx => ne_of_gt (hpos x hx))
  exact hpow.const_smul p.ν |>.congr (fun x _ => by rw [smul_eq_mul])
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Closed `C²` plus homogeneous endpoint derivative data gives the quadratic
decay needed by the elliptic resolver. -/
def sourceCoeffQuadraticDecay_of_closedC2_neumann_slice
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hC2 : ContDiffOn ℝ 2 (intervalDomainLift u) (Set.Icc (0 : ℝ) 1))
    (hN0 : Filter.Tendsto (deriv (intervalDomainLift u))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : Filter.Tendsto (deriv (intervalDomainLift u))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift u x) :
    SourceCoeffQuadraticDecay p u := by
  classical
  set g : ℝ → ℝ := fun x => p.ν * intervalDomainLift u x ^ p.γ with hg
  have hC2g : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1) := by
    simpa [g] using powerSource_contDiffOn_Icc (p := p) hC2 hpos
  obtain ⟨htend0, htend1⟩ :=
    powerSource_deriv_tendsto_endpoint_of_neumann
      (p := p) (u := u) hC2 hpos hN0 hN1
  have hbc0 : deriv g 0 = 0 := by
    simpa [g] using
      powerSource_deriv_endpoint_eq_zero (p := p) (u := u) hpos (Or.inl rfl)
  have hbc1 : deriv g 1 = 0 := by
    simpa [g] using
      powerSource_deriv_endpoint_eq_zero (p := p) (u := u) hpos (Or.inr rfl)
  have hH2 : IntervalWeakH2Neumann g := by
    simpa [g] using
      powerSource_intervalWeakH2Neumann
        (ν := p.ν) (γ := p.γ) (u := intervalDomainLift u)
        hC2g htend0 htend1 hbc0 hbc1
  let hdecay_exists := intervalWeakH2Neumann_cosineCoeff_quadratic_decay hH2
  let C := Classical.choose hdecay_exists
  have hC : 0 ≤ C := (Classical.choose_spec hdecay_exists).1
  have hdecay : ∀ k : ℕ, 1 ≤ k →
      |cosineCoeffs g k| ≤ C / ((k : ℝ) * Real.pi) ^ 2 :=
    (Classical.choose_spec hdecay_exists).2
  refine ⟨C, hC, fun k hk => ?_⟩
  have hkne : k ≠ 0 := by omega
  have hre_eq : (intervalNeumannResolverSourceCoeff p u k).re =
      cosineCoeffs g k := by
    unfold intervalNeumannResolverSourceCoeff cosineCoeffs g
    simp only [Complex.ofReal_re,
      Chemotaxis.HeatKernelGradientEstimates.unitIntervalNeumannCosineCoeff,
      if_neg hkne]
  rw [hre_eq]
  exact hdecay k hk
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The remaining non-resolver fields needed to regularize a coupled fixed
point.  These are exactly the parabolic/Schauder and trace fields not supplied
by the elliptic resolver lemmas in this file. -/
structure CoupledDuhamelClassicalCore
    (p : CM2Params) (T : ℝ) (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) : Prop where
  u_pos : ∀ t x, 0 < t → t < T → 0 < u t x
  u_nonneg : ∀ t, 0 < t → t < T → ∀ x : intervalDomainPoint, 0 ≤ u t x
  u_cont : ∀ t, 0 < t → t < T → Continuous (u t)
  u_closedC2 : ∀ t, 0 < t → t < T →
    ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1)
  u_neumann_left : ∀ t, 0 < t → t < T →
    Filter.Tendsto (deriv (intervalDomainLift (u t)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)
  u_neumann_right : ∀ t, 0 < t → t < T →
    Filter.Tendsto (deriv (intervalDomainLift (u t)))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)
  pde_u : ∀ t x, 0 < t → t < T → x ∈ intervalDomain.inside →
    intervalDomain.timeDeriv u t x =
      intervalDomain.laplacian (u t) x
        - p.χ₀ * intervalDomain.chemotaxisDiv p (u t)
            (coupledChemicalConcentration p u t) x
        + u t x * (p.a - p.b * (u t x) ^ p.α)
  classicalRegularity :
    intervalDomainClassicalRegularity T u (coupledChemicalConcentration p u)
  initialTrace : InitialTrace intervalDomain u₀ u
end Chemotaxis.IntervalCoupledRegularityBootstrap
end
end


