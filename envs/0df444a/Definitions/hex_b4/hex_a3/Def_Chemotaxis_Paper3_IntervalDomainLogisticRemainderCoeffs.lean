-- Prove2me | Definitions.hex_b4.hex_a3.Def_Chemotaxis_Paper3_IntervalDomainLogisticRemainderCoeffs
-- name    : Chemotaxis_Paper3_IntervalDomainLogisticRemainderCoeffs
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:20:53.160294+00:00
-- url     : https://prove2.me/theorems/b4a3e2f4-9edc-5e35-83dc-aedc25714569
-- title:
--   Cosine coefficients of the logistic remainder
-- statement:
--   For a density $u$ on the unit interval, the spatial profile is defined by $x\mapsto R_{u_*}(u(x))$, where $R_{u_*}(z)=z(a-bz^\alpha)+a\alpha(z-u_*)$. At a time $t$ and a mode $k\in\mathbb N$, the auxiliary identity identifies the modal logistic residual with
--   $$
--   \mathcal C_k\big[R_{u_*}(u(t,\cdot))\big].
--   $$
--   The reaction profile must be integrable over $[0,1]$. The excerpt lists a second interval integrability hypothesis but does not display its integrand.
--
--   The identity represents the logistic contribution in the full modal Duhamel equation by the cosine coefficient of the physical Taylor remainder.
-- source:
--   Chemotaxis/Paper3/IntervalDomainLogisticRemainderCoeffs.lean, lines 19-90, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8c.hex_e5.Def_Chemotaxis_Paper2_IntervalDomainResolverStrictPos
import Definitions.hex_24.hex_47.Def_Chemotaxis_Paper3_IntervalDomainEllipticRemainderCoeffs
import Definitions.hex_4a.hex_8d.Def_Chemotaxis_Paper3_IntervalDomainFullModeDuhamel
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
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Physical pointwise logistic remainder profile. -/
def paper3IntervalLogisticRemainderProfile
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  paper3LogisticRemainder p uStar (intervalDomainLift u x)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The modal logistic residual in the full Duhamel equation is exactly the
cosine coefficient of the pointwise Taylor remainder. -/
theorem paper3LogisticRemainderCoeffM_eq_cosine
    (p : CM2Params) (uStar : ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ)
    (hreact : IntervalIntegrable
      (fun x => paper3LogisticReaction p (intervalDomainLift (u t) x))
      volume 0 1)
    (hphi : IntervalIntegrable
      (paper3IntervalPerturbationProfile uStar (u t)) volume 0 1) :
    paper3LogisticRemainderCoeffM p uStar u t k =
      cosineCoeffs
        (paper3IntervalLogisticRemainderProfile p uStar (u t)) k := by
  let reactionProfile : ℝ → ℝ := fun x =>
    paper3LogisticReaction p (intervalDomainLift (u t) x)
  let phi : ℝ → ℝ := paper3IntervalPerturbationProfile uStar (u t)
  let linearProfile : ℝ → ℝ := fun x => p.a * p.α * phi x
  have hlinear : IntervalIntegrable linearProfile volume 0 1 :=
    hphi.const_mul (p.a * p.α)
  have hlogCoeff :
      cosineCoeffs (Chemotaxis.Paper2.IntervalDomainM.logisticLiftedM p (u t)) k =
        cosineCoeffs reactionProfile k := by
    apply paper3_cosineCoeffs_congr_on_Icc
    intro x hx
    have hx' : 0 ≤ x ∧ x ≤ 1 := hx
    simp [Chemotaxis.Paper2.IntervalDomainM.logisticLiftedM,
      reactionProfile, paper3LogisticReaction, intervalDomainLift, hx']
  have hpertCoeff :
      paper3PerturbationCoeffM u uStar t k = cosineCoeffs phi k := by
    rw [paper3PerturbationCoeffM]
    change cosineCoeffs (intervalDomainLift (u t)) k -
        paper3EquilibriumCosineCoeff uStar k = cosineCoeffs phi k
    have hconst :=
      Chemotaxis.IntervalDomainResolverStrictPos.cosineCoeffs_const uStar k
    unfold paper3EquilibriumCosineCoeff
    rw [← hconst]
    have hadd := cosineCoeffs_add_of_intervalIntegrable k hphi
      (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => uStar) volume 0 1)
    have hsum :
        cosineCoeffs (fun x => phi x + uStar) k =
          cosineCoeffs phi k + cosineCoeffs (fun _ : ℝ => uStar) k := hadd
    have hpoint : ∀ x, phi x + uStar = intervalDomainLift (u t) x := by
      intro x
      simp [phi, paper3IntervalPerturbationProfile]
    rw [show cosineCoeffs (intervalDomainLift (u t)) k =
        cosineCoeffs (fun x => phi x + uStar) k by
      apply congrArg (fun f : ℝ → ℝ => cosineCoeffs f k)
      funext x
      exact (hpoint x).symm]
    rw [hsum]
    ring
  have hlinearCoeff :
      cosineCoeffs linearProfile k =
        p.a * p.α * cosineCoeffs phi k := by
    exact cosineCoeffs_const_mul_of_intervalIntegrable
      (p.a * p.α) k hphi
  have hadd := cosineCoeffs_add_of_intervalIntegrable k hreact hlinear
  rw [paper3LogisticRemainderCoeffM, hlogCoeff, hpertCoeff,
    ← hlinearCoeff, ← hadd]
  apply congrArg (fun f : ℝ → ℝ => cosineCoeffs f k)
  funext x
  simp [linearProfile, phi,
    paper3IntervalLogisticRemainderProfile,
    paper3LogisticRemainder, paper3IntervalPerturbationProfile]
end
end Chemotaxis.Paper3
end


