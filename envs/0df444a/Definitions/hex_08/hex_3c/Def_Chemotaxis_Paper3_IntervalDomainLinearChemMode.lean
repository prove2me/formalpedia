-- Prove2me | Definitions.hex_08.hex_3c.Def_Chemotaxis_Paper3_IntervalDomainLinearChemMode
-- name    : Chemotaxis_Paper3_IntervalDomainLinearChemMode
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:20:45.902391+00:00
-- url     : https://prove2.me/theorems/083c5d47-332c-569e-bcc1-b843b62fa6a1
-- title:
--   Linear elliptic source and chemotactic mode correction
-- statement:
--   For a density profile $u(t,\cdot)$ continuous on $[0,1]$, the linearized power source at $u_*$ has cosine coefficients given by
--   $$
--   \mathcal C_k[\nu\gamma u_*^{\gamma-1}(u(t,\cdot)-u_*)]=\nu\gamma u_*^{\gamma-1}\mathcal C_k[u(t,\cdot)-u_*].
--   $$
--   An auxiliary identity pulls any real constant out of the sine pairing with any real profile at every index $k\in\mathbb N$. At a constant equilibrium $(u_*,v_*)$ with $m=1$, the coefficient of the eliminated linear signal flux agrees with the chemotactic correction in the Neumann modal growth rate. The supplied excerpt ends before the full hypothesis list for this last identity.
--
--   The identities identify the contribution of the eliminated signal to the full linearized multiplier and distinguish it from the multiplier for Neumann heat flow alone.
-- source:
--   Chemotaxis/Paper3/IntervalDomainLinearChemMode.lean, lines 22-129, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8c.hex_e5.Def_Chemotaxis_Paper2_IntervalDomainResolverStrictPos
import Definitions.hex_4a.hex_8d.Def_Chemotaxis_Paper3_IntervalDomainFullModeDuhamel
import Definitions.hex_24.hex_b8.Def_Chemotaxis_Paper3_IntervalDomainLocalNemytskiiBounds
import Definitions.hex_12.hex_f3.Def_Chemotaxis_Paper3_IntervalDomainResolvedSourceSineCoeff
import Definitions.hex_c8.hex_34.Def_Chemotaxis_Paper3_IntervalDomainSignalComponentBounds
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
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalConjugateCosineSeries
open Chemotaxis.IntervalPicardLimitCoeffConv
open Chemotaxis.IntervalDomainResolverStrictPos
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Linear elliptic source coefficients are the scalar derivative of the
power source times the perturbation cosine coefficients. -/
theorem paper3LinearEllipticSourceCoeffReal_eq_perturbationCoeffM
    (p : CM2Params) (uStar : ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ)
    (hUcont : ContinuousOn (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1)) :
    paper3LinearEllipticSourceCoeffReal p uStar (u t) k =
      (p.ν * paper3PowerDeriv p.γ uStar) *
        paper3PerturbationCoeffM u uStar t k := by
  have hphi : IntervalIntegrable
      (paper3IntervalPerturbationProfile uStar (u t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hUcont.sub continuousOn_const
  unfold paper3LinearEllipticSourceCoeffReal
  rw [show paper3IntervalEllipticLinearProfile p uStar (u t) =
      fun x => (p.ν * paper3PowerDeriv p.γ uStar) *
        paper3IntervalPerturbationProfile uStar (u t) x by rfl]
  rw [cosineCoeffs_const_mul_of_intervalIntegrable
      (p.ν * paper3PowerDeriv p.γ uStar) k hphi]
  rw [show paper3IntervalPerturbationProfile uStar (u t) =
      fun x => intervalDomainLift (u t) x - uStar by rfl]
  rw [cosineCoeffs_sub_eq hUcont continuousOn_const k]
  rw [cosineCoeffs_const]
  simp only [paper3PerturbationCoeffM, solutionCoeffM,
    paper3EquilibriumCosineCoeff]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
lemma intervalSineInner_const_mul_p3
    (c : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    intervalSineInner (fun x => c * f x) k =
      c * intervalSineInner f k := by
  unfold intervalSineInner
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk, if_neg hk]
    rw [show (∫ y in (0 : ℝ)..1,
        Real.sin ((k : ℝ) * Real.pi * y) * (c * f y)) =
      c * ∫ y in (0 : ℝ)..1,
        Real.sin ((k : ℝ) * Real.pi * y) * f y by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y _
      ring]
    ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The eliminated linear signal flux produces exactly the chemotaxis part of
the full modal growth rate.  This is the complete multiplier, not the pure
Neumann heat multiplier. -/
theorem paper3LinearChemFlux_mode_eq_growthCorrection
    (p : CM2Params) (hm : p.m = 1)
    {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ)
    (hUcont : ContinuousOn (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1))
    (hsource_lin : Summable fun n : ℕ =>
      (paper3LinearEllipticSourceCoeffReal p uStar (u t) n) ^ 2) :
    -p.χ₀ * (((k : ℝ) * Real.pi) *
        intervalSineInner
          (fun x =>
            uStar ^ p.m * paper3SensitivityFactor p.β vStar *
              paper3LinearSignalGradient p uStar (u t) x) k) =
      (unitIntervalCosineEigenvalue k +
          unitIntervalLinearizedGrowth p uStar vStar k + p.a * p.α) *
        paper3PerturbationCoeffM u uStar t k := by
  rw [intervalSineInner_const_mul_p3]
  unfold paper3LinearSignalGradient
  rw [intervalSineInner_paper3ResolvedSourceGradient p hsource_lin k]
  rw [paper3LinearEllipticSourceCoeffReal_eq_perturbationCoeffM
    p uStar u t k hUcont]
  simp only [paper3SensitivityFactor]
  have hu : 0 < uStar := heq.u_pos
  have hvbase : 0 < 1 + vStar := by linarith [heq.v_nonneg]
  have hmu : 0 < p.μ + unitIntervalNeumannSpectrum.eigenvalue k :=
    intervalNeumannResolver_denom_pos p k
  have hpowU :
      uStar ^ p.m * uStar ^ (p.γ - 1) =
        uStar ^ (p.m + p.γ - 1) := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  have hpowV :
      (1 + vStar) ^ (-p.β) = 1 / (1 + vStar) ^ p.β := by
    simpa [one_div] using Real.rpow_neg hvbase.le p.β
  simp only [unitIntervalLinearizedGrowth, sigma,
    unitIntervalCosineEigenvalue, unitIntervalNeumannSpectrum,
    paper3PowerDeriv, intervalNeumannResolverGradWeight]
  rw [hm, hpowV]
  have hpowUone :
      uStar ^ (1 : ℝ) * uStar ^ (p.γ - 1) = uStar ^ p.γ := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  have hpowExp : uStar ^ (1 + p.γ - 1) = uStar ^ p.γ := by
    congr 1
    ring
  rw [hpowExp]
  field_simp [ne_of_gt hmu, ne_of_gt (Real.rpow_pos_of_pos hvbase p.β)]
  ring_nf at hpowUone ⊢
  have hcombine :
      uStar ^ (1 : ℝ) * p.γ * uStar ^ (-1 + p.γ) =
        p.γ * uStar ^ p.γ := by
    calc
      uStar ^ (1 : ℝ) * p.γ * uStar ^ (-1 + p.γ) =
          p.γ * (uStar ^ (1 : ℝ) * uStar ^ (-1 + p.γ)) := by ring
      _ = p.γ * uStar ^ p.γ := by rw [hpowUone]
  rw [hcombine]
end
end Chemotaxis.Paper3
end


