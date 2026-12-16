-- Prove2me | Definitions.hex_31.hex_fd.Def_Chemotaxis_Paper3_IntervalDomainSignalRegularityConstruction
-- name    : Chemotaxis_Paper3_IntervalDomainSignalRegularityConstruction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:00:27.962079+00:00
-- url     : https://prove2.me/theorems/31fdfcac-a322-59f9-ab54-1d6efa5f969c
-- title:
--   Source regularity and signal decomposition on positive classical slices
-- statement:
--   These results concern the restriction of a classical solution on the unit interval to a positive time within its time domain. Both elliptic source components have weak $H^2$ regularity with homogeneous Neumann conditions. The nonlinear source component is obtained by the algebraic split
--   $$
--   f_{\mathrm{rem}}=f-f_*-f_{\mathrm{lin}},
--   $$
--   where $f$ is the full elliptic source and $f_*$ is its constant part. A second result supplies the data for the physical resolver decomposition on such a slice, including the four square-summability conditions furnished by the interval cosine Bessel estimate.
--
--   These results supply the source regularity and series summability needed for the signal decomposition from the classical solution itself, without requiring global smoothness of zero extensions or a separate spectral summability assumption.
-- source:
--   Chemotaxis/Paper3/IntervalDomainSignalRegularityConstruction.lean, lines 20-211, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_bf.hex_fa.Def_Chemotaxis_Paper2_IntervalSpectralBasicLemmas
import Definitions.hex_7e.hex_72.Def_Chemotaxis_Paper3_IntervalDomainSolutionSignalDecomposition
import Definitions.hex_bd.hex_2a.Def_Chemotaxis_Paper3_IntervalDomainWeakH2Algebra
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
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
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
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Both eliminated elliptic source components are genuine weak `H²_N`
profiles on every positive classical slice.  The nonlinear component is
obtained algebraically as full source minus its constant and linear parts;
this avoids imposing false global smoothness on the interval zero extension. -/
theorem paper3SignalSourceRegularity_of_classical_slice
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (_heq : Paper3ConstantEquilibrium p uStar vStar) :
    Nonempty
      (ResolvedSourceProfileRegularity
          (paper3IntervalEllipticLinearProfile p uStar (u t)) ×
        ResolvedSourceProfileRegularity
          (paper3IntervalEllipticRemainderProfile p uStar (u t))) := by
  let phi : ℝ → ℝ := paper3IntervalPerturbationProfile uStar (u t)
  let lin : ℝ → ℝ := paper3IntervalEllipticLinearProfile p uStar (u t)
  let src : ℝ → ℝ := fun x => p.ν * intervalDomainLift (u t) x ^ p.γ
  let eqSrc : ℝ → ℝ := fun _x => p.ν * uStar ^ p.γ
  let quad : ℝ → ℝ := paper3IntervalEllipticRemainderProfile p uStar (u t)
  have huC2 : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  obtain ⟨huN0, huN1⟩ := (hsol.regularity.2.2.2.1 t ht).1
  have hubc0 : deriv (intervalDomainLift (u t)) 0 = 0 :=
    (hsol.regularity.2.2.2.2.1 t ht).1.2.1
  have hubc1 : deriv (intervalDomainLift (u t)) 1 = 0 :=
    (hsol.regularity.2.2.2.2.1 t ht).1.2.2
  have hphiC2 : ContDiffOn ℝ 2 phi (Set.Icc (0 : ℝ) 1) := by
    exact huC2.sub contDiffOn_const
  have hlinC2 : ContDiffOn ℝ 2 lin (Set.Icc (0 : ℝ) 1) := by
    exact contDiffOn_const.mul (huC2.sub contDiffOn_const)
  have hlinDeriv : deriv lin = fun x =>
      (p.ν * paper3PowerDeriv p.γ uStar) *
        deriv (intervalDomainLift (u t)) x := by
    funext x
    change deriv (fun y =>
      (p.ν * paper3PowerDeriv p.γ uStar) *
        (intervalDomainLift (u t) y - uStar)) x = _
    rw [deriv_const_mul_field, deriv_sub_const]
  have hlinN0 : Filter.Tendsto (deriv lin)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    rw [hlinDeriv]
    simpa using tendsto_const_nhds.mul huN0
  have hlinN1 : Filter.Tendsto (deriv lin)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    rw [hlinDeriv]
    simpa using tendsto_const_nhds.mul huN1
  have hlinbc0 : deriv lin 0 = 0 := by
    rw [hlinDeriv]
    change (p.ν * paper3PowerDeriv p.γ uStar) *
      deriv (intervalDomainLift (u t)) 0 = 0
    rw [hubc0, mul_zero]
  have hlinbc1 : deriv lin 1 = 0 := by
    rw [hlinDeriv]
    change (p.ν * paper3PowerDeriv p.γ uStar) *
      deriv (intervalDomainLift (u t)) 1 = 0
    rw [hubc1, mul_zero]
  let HlinWeak : IntervalWeakH2Neumann lin :=
    intervalWeakH2Neumann_of_contDiffOn
      hlinC2 hlinN0 hlinN1 hlinbc0 hlinbc1
  have hlinCont : ContinuousOn lin (Set.Icc (0 : ℝ) 1) := hlinC2.continuousOn
  let Hlin : ResolvedSourceProfileRegularity lin :=
    resolvedSourceProfileRegularity_of_weakH2 HlinWeak hlinCont
  have hsrcC2 : ContDiffOn ℝ 2 src (Set.Icc (0 : ℝ) 1) := by
    simpa [src] using source_contDiffOn_Icc hsol ht
  obtain ⟨hsrcN0, hsrcN1⟩ := source_deriv_tendsto_endpoint hsol ht
  have hsrcbc0 : deriv src 0 = 0 := by
    simpa [src] using source_deriv_endpoint_eq_zero hsol ht (Or.inl rfl)
  have hsrcbc1 : deriv src 1 = 0 := by
    simpa [src] using source_deriv_endpoint_eq_zero hsol ht (Or.inr rfl)
  let HsrcWeak : IntervalWeakH2Neumann src :=
    intervalWeakH2Neumann_of_contDiffOn
      hsrcC2 hsrcN0 hsrcN1 hsrcbc0 hsrcbc1
  let HeqWeak : IntervalWeakH2Neumann eqSrc := intervalWeakH2Neumann_const _
  have hsrcInt : IntervalIntegrable src volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hsrcC2.continuousOn
  have heqInt : IntervalIntegrable eqSrc volume 0 1 := by
    exact intervalIntegrable_const
  have hlinInt : IntervalIntegrable lin volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hlinCont
  let HsrcMinusEq : IntervalWeakH2Neumann (fun x => src x - eqSrc x) :=
    Chemotaxis.Paper3.IntervalWeakH2Neumann.sub
      HsrcWeak HeqWeak hsrcInt heqInt
  let HquadRaw : IntervalWeakH2Neumann
      (fun x => (src x - eqSrc x) - lin x) :=
    Chemotaxis.Paper3.IntervalWeakH2Neumann.sub
      HsrcMinusEq HlinWeak (hsrcInt.sub heqInt) hlinInt
  have hquadEq : (fun x => (src x - eqSrc x) - lin x) = quad := by
    funext x
    dsimp [src, eqSrc, lin, quad, paper3IntervalEllipticLinearProfile,
      paper3IntervalPerturbationProfile, paper3IntervalEllipticRemainderProfile,
      paper3EllipticSourceRemainder, paper3PowerLinearizationRemainder]
    ring
  have HquadWeak : IntervalWeakH2Neumann quad := by
    rw [← hquadEq]
    exact HquadRaw
  have hquadCont : ContinuousOn quad (Set.Icc (0 : ℝ) 1) := by
    rw [← hquadEq]
    exact (hsrcC2.continuousOn.sub continuousOn_const).sub hlinCont
  let Hquad : ResolvedSourceProfileRegularity quad :=
    resolvedSourceProfileRegularity_of_weakH2 HquadWeak hquadCont
  exact ⟨⟨by simpa [lin] using Hlin, by simpa [quad] using Hquad⟩⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The exact physical resolver split data are automatic on a positive
classical slice.  All four square-summability fields come from the interval
cosine Bessel estimate, not from a carried spectral hypothesis. -/
theorem intervalSolutionSignalSplitData_of_classical_slice
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    IntervalSolutionSignalSplitData p uStar (u t) := by
  have huC2 : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have huCont := huC2.continuousOn
  let lin : ℝ → ℝ := paper3IntervalEllipticLinearProfile p uStar (u t)
  let src : ℝ → ℝ := fun x => p.ν * intervalDomainLift (u t) x ^ p.γ
  let eqSrc : ℝ → ℝ := fun _x => p.ν * uStar ^ p.γ
  let quad : ℝ → ℝ := paper3IntervalEllipticRemainderProfile p uStar (u t)
  have hlinCont : ContinuousOn lin (Set.Icc (0 : ℝ) 1) := by
    dsimp [lin, paper3IntervalEllipticLinearProfile,
      paper3IntervalPerturbationProfile]
    exact continuousOn_const.mul (huCont.sub continuousOn_const)
  have hsrcCont : ContinuousOn src (Set.Icc (0 : ℝ) 1) := by
    simpa [src] using source_continuousOn_Icc hsol ht
  have hquadEq : (fun x => (src x - eqSrc x) - lin x) = quad := by
    funext x
    dsimp [src, eqSrc, lin, quad, paper3IntervalEllipticLinearProfile,
      paper3IntervalPerturbationProfile, paper3IntervalEllipticRemainderProfile,
      paper3EllipticSourceRemainder, paper3PowerLinearizationRemainder]
    ring
  have hquadCont : ContinuousOn quad (Set.Icc (0 : ℝ) 1) := by
    rw [← hquadEq]
    exact (hsrcCont.sub continuousOn_const).sub hlinCont
  have hlinLp : MemLp lin 2 (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hlinCont
  have hquadLp : MemLp quad 2 (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hquadCont
  have hlinSum :=
    (Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hlinLp).1
  have hquadSum :=
    (Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hquadLp).1
  let srcEq : ℝ → ℝ := fun x =>
    p.ν * intervalDomainLift (fun _ : intervalDomainPoint => uStar) x ^ p.γ
  have hconstCont : ContinuousOn
      (intervalDomainLift (fun _ : intervalDomainPoint => uStar))
      (Set.Icc (0 : ℝ) 1) := by
    have hc : ContinuousOn (fun _x : ℝ => uStar)
        (Set.Icc (0 : ℝ) 1) := continuousOn_const
    refine hc.congr ?_
    intro x hx
    simp [intervalDomainLift, hx]
  have hsrcEqCont : ContinuousOn srcEq (Set.Icc (0 : ℝ) 1) := by
    dsimp [srcEq]
    exact continuousOn_const.mul
      (hconstCont.rpow_const (fun _ _ => Or.inr p.hγ.le))
  have hsrcLp : MemLp src 2 (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hsrcCont
  have hsrcEqLp : MemLp srcEq 2 (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hsrcEqCont
  have hsrcSum :=
    (Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hsrcLp).1
  have hsrcEqSum :=
    (Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hsrcEqLp).1
  refine
    { linear_integrable := by
        apply ContinuousOn.intervalIntegrable
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hlinCont
      remainder_integrable := by
        apply ContinuousOn.intervalIntegrable
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hquadCont
      source_sq_summable := by
        refine hsrcSum.congr (fun k => ?_)
        rw [show (Chemotaxis.PDE.intervalNeumannResolverSourceCoeff p (u t) k).re =
            cosineCoeffs src k by
          simp only [Chemotaxis.PDE.intervalNeumannResolverSourceCoeff,
            Complex.ofReal_re, cosineCoeffs, src]]
      equilibrium_source_sq_summable := by
        refine hsrcEqSum.congr (fun k => ?_)
        rw [show (Chemotaxis.PDE.intervalNeumannResolverSourceCoeff p
            (fun _ : intervalDomainPoint => uStar) k).re = cosineCoeffs srcEq k by
          simp only [Chemotaxis.PDE.intervalNeumannResolverSourceCoeff,
            Complex.ofReal_re, cosineCoeffs, srcEq]]
      linear_source_sq_summable := by
        simpa [paper3LinearEllipticSourceCoeffReal, lin] using hlinSum
      remainder_source_sq_summable := by
        simpa [paper3QuadraticEllipticSourceCoeffReal, quad] using hquadSum }
end
end Chemotaxis.Paper3
end


