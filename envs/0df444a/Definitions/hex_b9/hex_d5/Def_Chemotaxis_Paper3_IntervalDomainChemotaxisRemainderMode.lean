-- Prove2me | Definitions.hex_b9.hex_d5.Def_Chemotaxis_Paper3_IntervalDomainChemotaxisRemainderMode
-- name    : Chemotaxis_Paper3_IntervalDomainChemotaxisRemainderMode
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:48:06.559012+00:00
-- url     : https://prove2.me/theorems/b9d5604f-fd35-58e8-9179-92c0c63712e9
-- title:
--   Chemotactic flux remainders and interval mode coefficients
-- statement:
--   Let $S_\beta$ denote the sensitivity factor and $G_{u_*}[u]$ the linearized signal gradient at the homogeneous equilibrium. The linear flux and the flux remainder are defined by
--   $$
--   F_{\mathrm{lin}}[u]=u_*^m S_\beta(v_*)G_{u_*}[u],\qquad F_{\mathrm{rem}}[u,v]=F[u,v]-F_{\mathrm{lin}}[u].
--   $$
--   An auxiliary identity states that the $k$th sine coefficient of $f-g$ is the difference of the corresponding coefficients for each $k\in\mathbb N$, provided both functions are integrable on $[0,1]$. For $m=1$ at a spatially homogeneous equilibrium with $u_*>0$, $v_*\ge0$, vanishing logistic reaction, and $\mu v_*=\nu u_*^\gamma$, the chemotactic modal remainder after subtraction of the full diagonal linear contribution equals the corresponding divergence coefficient of $F_{\mathrm{rem}}$. The excerpt cuts off the remaining regularity hypotheses of this identity.
--
--   This identity locates the nonlinear modal residual in the physical flux remainder after the complete linear mode contribution has been removed.
-- source:
--   Chemotaxis/Paper3/IntervalDomainChemotaxisRemainderMode.lean, lines 17-88, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_08.hex_3c.Def_Chemotaxis_Paper3_IntervalDomainLinearChemMode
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
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
def paper3LinearChemFluxProfile
    (p : CM2Params) (uStar vStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  uStar ^ p.m * paper3SensitivityFactor p.β vStar *
    paper3LinearSignalGradient p uStar u x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
def paper3ChemFluxRemainderProfileM
    (p : CM2Params) (uStar vStar : ℝ)
    (u v : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  intervalFluxM p u v x -
    paper3LinearChemFluxProfile p uStar vStar u x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
lemma intervalSineInner_sub_p3
    {f g : ℝ → ℝ} (k : ℕ)
    (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    intervalSineInner (fun x => f x - g x) k =
      intervalSineInner f k - intervalSineInner g k := by
  unfold intervalSineInner
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk, if_neg hk, if_neg hk]
    have hsin : ContinuousOn
        (fun x : ℝ => Real.sin ((k : ℝ) * Real.pi * x))
        (Set.uIcc (0 : ℝ) 1) := by fun_prop
    have hfi : IntervalIntegrable
        (fun x => Real.sin ((k : ℝ) * Real.pi * x) * f x)
        volume 0 1 := hf.continuousOn_mul hsin
    have hgi : IntervalIntegrable
        (fun x => Real.sin ((k : ℝ) * Real.pi * x) * g x)
        volume 0 1 := hg.continuousOn_mul hsin
    rw [show (∫ x in (0 : ℝ)..1,
        Real.sin ((k : ℝ) * Real.pi * x) * (f x - g x)) =
      (∫ x in (0 : ℝ)..1,
        Real.sin ((k : ℝ) * Real.pi * x) * f x) -
      (∫ x in (0 : ℝ)..1,
        Real.sin ((k : ℝ) * Real.pi * x) * g x) by
      rw [← intervalIntegral.integral_sub hfi hgi]
      apply intervalIntegral.integral_congr
      intro x _
      ring]
    ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- After removal of the complete diagonal linear multiplier, the chemotaxis
modal remainder is exactly the divergence coefficient of the nonlinear flux
remainder. -/
theorem paper3ChemotaxisRemainderCoeffM_eq_fluxRemainder
    (p : CM2Params) (hm : p.m = 1)
    {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (u v : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ)
    (hUcont : ContinuousOn (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1))
    (hsource_lin : Summable fun n : ℕ =>
      (paper3LinearEllipticSourceCoeffReal p uStar (u t) n) ^ 2)
    (hflux : IntervalIntegrable (intervalFluxM p (u t) (v t)) volume 0 1)
    (hlinear : IntervalIntegrable
      (paper3LinearChemFluxProfile p uStar vStar (u t)) volume 0 1) :
    paper3ChemotaxisRemainderCoeffM
        p uStar vStar u v t k =
      -p.χ₀ * (((k : ℝ) * Real.pi) *
        intervalSineInner
          (paper3ChemFluxRemainderProfileM
            p uStar vStar (u t) (v t)) k) := by
  have hlinMode := paper3LinearChemFlux_mode_eq_growthCorrection
    p hm heq u t k hUcont hsource_lin
  unfold paper3ChemotaxisRemainderCoeffM
  rw [← hlinMode]
  unfold paper3ChemFluxRemainderProfileM
  rw [intervalSineInner_sub_p3 k hflux hlinear]
  unfold paper3LinearChemFluxProfile
  ring
end
end Chemotaxis.Paper3
end


