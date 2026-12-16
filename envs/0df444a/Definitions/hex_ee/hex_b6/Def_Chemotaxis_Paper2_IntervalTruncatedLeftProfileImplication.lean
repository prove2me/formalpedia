-- Prove2me | Definitions.hex_ee.hex_b6.Def_Chemotaxis_Paper2_IntervalTruncatedLeftProfileImplication
-- name    : Chemotaxis_Paper2_IntervalTruncatedLeftProfileImplication
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:10:12.871489+00:00
-- url     : https://prove2.me/theorems/eeb64286-0cde-584a-94d8-2c9bf9803c02
-- title:
--   Propagation of the initial gradient profile and uniform control after restart
-- statement:
--   For the $n$th iterate on the unit interval, let $\widetilde u_n$ denote its spatial extension to $\mathbb R$. Gradient control by the initial profile requires, for each $0<\tau\le\ell$, both a bound on the derivative values at every real spatial point and differentiability at each point of the open interval
--
--   $$
--   \bigl(\forall x\in\mathbb R,\ |\partial_x\widetilde u_n(\tau,x)|\le P(\tau)\bigr)\quad\text{and}\quad\bigl(\forall x\in(0,1),\ \widetilde u_n(\tau,\cdot)\text{ is differentiable at }x\bigr).
--   $$
--
--   The propagation hypotheses include this control for $n=0$ and source control conditional on the same property for iterate $n$, for every $n\ge0$, every $0<s\le\ell$ and every $y\in\mathbb R$. Under the propagation hypotheses, the profile controls every iterate. Separately, if $M\ge0$ and $0<\tau\le\sigma$, then $P(\sigma)\le P(\tau)$.
--
--   If $M\ge0$, $a>0$, every iterate satisfies the profile bound and $P(a)\le G$, then every iterate has the uniform derivative bound $G$ at each real spatial point for every time in $[a,\ell]$, with differentiability on $(0,1)$ at each such time. This converts the singular initial-time estimate into time-independent control on the positive-time restart interval.
-- source:
--   Chemotaxis/Paper2/IntervalTruncatedLeftProfileImplication.lean, lines 23-100, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_bb.hex_15.Def_Chemotaxis_Paper2_IntervalTruncatedLeftProfile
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
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set
open scoped BigOperators Topology Real
noncomputable section
namespace Chemotaxis.Paper2.TruncatedGradientWindow
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
/-- Pointwise gradient control by the left Volterra profile on `(0, lo]`. -/
abbrev IterGradLeftProfile
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (M A_L A_F B_F chi lo : ℝ) (n : ℕ) : Prop :=
  ∀ tau, 0 < tau → tau ≤ lo →
    (∀ x : ℝ, |deriv (intervalDomainLift (U n tau)) x|
      ≤ truncLeftProfile M A_L A_F B_F chi lo tau) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (intervalDomainLift (U n tau)) x
/-- The left profile `P(t) = C / sqrt(t) + D` is decreasing in positive time. -/
theorem truncLeftProfile_anti_mono_time
    {M A_L A_F B_F chi lo tau sigma : ℝ}
    (hM : 0 ≤ M) (htau : 0 < tau) (hts : tau ≤ sigma) :
    truncLeftProfile M A_L A_F B_F chi lo sigma
      ≤ truncLeftProfile M A_L A_F B_F chi lo tau := by
  unfold truncLeftProfile truncLeftSingularC
  have hdiv :
      heatGradientLinftyLinftyConstant * M / Real.sqrt sigma
        ≤ heatGradientLinftyLinftyConstant * M / Real.sqrt tau :=
    div_le_div_of_nonneg_left
    (mul_nonneg heatGradientLinftyLinftyConstant_nonneg hM)
    (Real.sqrt_pos_of_pos htau)
    (Real.sqrt_le_sqrt hts)
  simpa [add_comm, add_left_comm, add_assoc] using
    add_le_add_left hdiv (truncLeftD M A_L A_F B_F chi lo)
/-- Convert profile control on `(0, lo]` into a flat bound on `[a, lo]`. -/
theorem IterGradOnWindow.of_left_profile
    {U : ℕ → ℝ → intervalDomainPoint → ℝ}
    {M A_L A_F B_F chi a lo G : ℝ}
    (hM : 0 ≤ M) (ha : 0 < a)
    (hprofile : ∀ n : ℕ, IterGradLeftProfile U M A_L A_F B_F chi lo n)
    (hPaG : truncLeftProfile M A_L A_F B_F chi lo a ≤ G) :
    ∀ n : ℕ, IterGradOnWindow U a lo n G := by
  intro n t hat htlo
  have htpos : 0 < t := lt_of_lt_of_le ha hat
  exact
    ⟨fun x =>
      ((hprofile n t htpos htlo).1 x).trans
        ((truncLeftProfile_anti_mono_time (M := M) (A_L := A_L) (A_F := A_F)
          (B_F := B_F) (chi := chi) (lo := lo) hM ha hat).trans hPaG),
      (hprofile n t htpos htlo).2⟩
/-- Analytic inputs needed to propagate the left Volterra profile. -/
structure TruncatedLeftProfileHypotheses
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (Src : ℕ → ℝ → ℝ → ℝ)
    (M A_L A_F B_F chi lo : ℝ) : Prop where
  hbase : IterGradLeftProfile U M A_L A_F B_F chi lo 0
  hsource_of_profile : ∀ n : ℕ,
    IterGradLeftProfile U M A_L A_F B_F chi lo n →
      ∀ s, 0 < s → s ≤ lo → ∀ y : ℝ,
        |Src n s y| ≤
          truncLeftSourceConst A_L A_F chi
            + truncLeftBeta B_F chi
              * truncLeftProfile M A_L A_F B_F chi lo s
  hkernel_step : ∀ n : ℕ,
    IterGradLeftProfile U M A_L A_F B_F chi lo n →
    (∀ s, 0 < s → s ≤ lo → ∀ y : ℝ,
      |Src n s y| ≤
        truncLeftSourceConst A_L A_F chi
          + truncLeftBeta B_F chi
            * truncLeftProfile M A_L A_F B_F chi lo s) →
      IterGradLeftProfile U M A_L A_F B_F chi lo (n + 1)
/-- Structural induction for the left Volterra profile. -/
theorem truncLeftProfile_all_of_hypotheses
    {U : ℕ → ℝ → intervalDomainPoint → ℝ}
    {Src : ℕ → ℝ → ℝ → ℝ}
    {M A_L A_F B_F chi lo : ℝ}
    (W : TruncatedLeftProfileHypotheses U Src M A_L A_F B_F chi lo) :
    ∀ n : ℕ, IterGradLeftProfile U M A_L A_F B_F chi lo n := by
  intro n
  induction n with
  | zero => exact W.hbase
  | succ n IH =>
      exact W.hkernel_step n IH (W.hsource_of_profile n IH)
end Chemotaxis.Paper2.TruncatedGradientWindow
end
end


