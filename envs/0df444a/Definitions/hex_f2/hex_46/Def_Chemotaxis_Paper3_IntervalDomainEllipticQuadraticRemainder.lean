-- Prove2me | Definitions.hex_f2.hex_46.Def_Chemotaxis_Paper3_IntervalDomainEllipticQuadraticRemainder
-- name    : Chemotaxis_Paper3_IntervalDomainEllipticQuadraticRemainder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:35:25.24135+00:00
-- url     : https://prove2.me/theorems/f246ddda-f30b-59c4-bdae-662a380edf75
-- title:
--   Quadratic Taylor remainder of the elliptic power source
-- statement:
--   For $\gamma\in\mathbb R$ and $u_*>0$, let $I_*=[u_*/2,3u_*/2]$. The derivative of the power map on this interval is $d_\gamma(x)=\gamma x^{\gamma-1}$. The Taylor remainder is $r(x)=x^\gamma-u_*^\gamma-d_\gamma(u_*)(x-u_*)$, and the elliptic source remainder is $\nu r(x)$. The auxiliary estimates give positive constants $L$, $K_1$, and $K_2$, chosen before the points in $I_*$, such that
--
--   $$
--   \begin{aligned}
--   |d_\gamma(x)-d_\gamma(y)|&\le L|x-y| &&\text{for all }x,y\in I_*,\\
--   |r(x)|&\le K_1|x-u_*|^2 &&\text{for all }x\in I_*,\\
--   |\nu r(x)|&\le K_2|x-u_*|^2 &&\text{for all }x\in I_*.
--   \end{aligned}
--   $$
--
--   These estimates control the nonlinear part of the elliptic source by the square of the density perturbation throughout the fixed positive interval.
-- source:
--   Chemotaxis/Paper3/IntervalDomainEllipticQuadraticRemainder.lean, lines 19-125, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1f.hex_8d.Def_Chemotaxis_Paper3_IntervalDomainLogisticRemainder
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
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Set Real
noncomputable section
/-- First derivative of the positive power map. -/
def paper3PowerDeriv (gamma z : ℝ) : ℝ :=
  gamma * z ^ (gamma - 1)
/-- The derivative of `z ↦ z^γ` is locally Lipschitz on a fixed positive
neighborhood of `u*`. -/
theorem paper3PowerDeriv_local_lipschitz
    {gamma uStar : ℝ} (huStar : 0 < uStar) :
    ∃ L > 0, ∀ x ∈ Set.Icc (uStar / 2) (3 * uStar / 2),
      ∀ y ∈ Set.Icc (uStar / 2) (3 * uStar / 2),
        |paper3PowerDeriv gamma x - paper3PowerDeriv gamma y| ≤
          L * |x - y| := by
  let I : Set ℝ := Set.Icc (uStar / 2) (3 * uStar / 2)
  let second : ℝ → ℝ := fun z =>
    gamma * (gamma - 1) * z ^ (gamma - 2)
  have hlower : 0 < uStar / 2 := by linarith
  have hpos : ∀ z ∈ I, 0 < z := by
    intro z hz
    exact lt_of_lt_of_le hlower hz.1
  have hsecond_cont : ContinuousOn second I := by
    have hpow : ContinuousOn (fun z : ℝ => z ^ (gamma - 2)) I :=
      continuousOn_id.rpow_const (fun z hz => Or.inl (hpos z hz).ne')
    exact continuousOn_const.mul hpow
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsecond_cont
  have huI : uStar ∈ I := by
    constructor <;> linarith
  have hM0 : 0 ≤ M :=
    (norm_nonneg (second uStar)).trans (hM uStar huI)
  let L : ℝ := M + 1
  have hL : 0 < L := by dsimp [L]; linarith
  refine ⟨L, hL, ?_⟩
  intro x hx y hy
  have hder : ∀ z ∈ I,
      HasDerivWithinAt (paper3PowerDeriv gamma) (second z) I z := by
    intro z hz
    have hzpos := hpos z hz
    have hpow : HasDerivAt (fun w : ℝ => w ^ (gamma - 1))
        ((gamma - 1) * z ^ (gamma - 2)) z := by
      convert Real.hasDerivAt_rpow_const
        (x := z) (p := gamma - 1) (Or.inl hzpos.ne') using 1
      ring_nf
    have hmul := hpow.const_mul gamma
    convert hmul.hasDerivWithinAt using 1 <;> (try rfl)
    simp only [second]
    ring
  have hbound : ∀ z ∈ I, ‖second z‖ ≤ L := by
    intro z hz
    exact (hM z hz).trans (by dsimp [L]; linarith)
  have hmv :
      ‖paper3PowerDeriv gamma x - paper3PowerDeriv gamma y‖ ≤
        L * ‖x - y‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hder hbound (convex_Icc _ _) hy hx
  simpa [I, Real.norm_eq_abs] using hmv
/-- Quadratic Taylor remainder for the positive power source. -/
def paper3PowerLinearizationRemainder
    (gamma uStar z : ℝ) : ℝ :=
  z ^ gamma - uStar ^ gamma -
    paper3PowerDeriv gamma uStar * (z - uStar)
theorem paper3Power_quadratic_remainder
    {gamma uStar : ℝ} (huStar : 0 < uStar) :
    ∃ K > 0, ∀ x ∈ Set.Icc (uStar / 2) (3 * uStar / 2),
      |paper3PowerLinearizationRemainder gamma uStar x| ≤
        K * |x - uStar| ^ 2 := by
  rcases paper3PowerDeriv_local_lipschitz huStar with
    ⟨K, hK, hLip⟩
  have huI : uStar ∈ Set.Icc (uStar / 2) (3 * uStar / 2) := by
    constructor <;> linarith
  refine ⟨K, hK, ?_⟩
  intro x hx
  have hrem := quadratic_remainder_le_of_deriv_lipschitzOn
    (f := fun z : ℝ => z ^ gamma)
    (f' := paper3PowerDeriv gamma)
    (s := Set.Icc (uStar / 2) (3 * uStar / 2))
    (L := K) (x := x) (y := uStar)
    (convex_Icc _ _) hK.le
    (fun z hz => by
      have hzpos : 0 < z :=
        lt_of_lt_of_le (by linarith [huStar]) hz.1
      simpa [paper3PowerDeriv] using
        (Real.hasDerivAt_rpow_const
          (x := z) (p := gamma) (Or.inl hzpos.ne')))
    hLip hx huI
  simpa [paper3PowerLinearizationRemainder] using hrem
/-- The actual elliptic source remainder, including its coefficient `ν`. -/
def paper3EllipticSourceRemainder
    (p : CM2Params) (uStar z : ℝ) : ℝ :=
  p.ν * paper3PowerLinearizationRemainder p.γ uStar z
theorem paper3EllipticSource_quadratic_remainder
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar) :
    ∃ K > 0, ∀ x ∈ Set.Icc (uStar / 2) (3 * uStar / 2),
      |paper3EllipticSourceRemainder p uStar x| ≤
        K * |x - uStar| ^ 2 := by
  rcases paper3Power_quadratic_remainder (gamma := p.γ) huStar with
    ⟨K₀, hK₀, hrem⟩
  let K : ℝ := p.ν * K₀
  have hK : 0 < K := mul_pos p.hν hK₀
  refine ⟨K, hK, ?_⟩
  intro x hx
  have h := hrem x hx
  rw [paper3EllipticSourceRemainder, abs_mul, abs_of_pos p.hν]
  simpa [K, mul_assoc] using mul_le_mul_of_nonneg_left h p.hν.le
end
end Chemotaxis.Paper3
end


