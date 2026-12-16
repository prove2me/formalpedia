-- Prove2me | Definitions.hex_6d.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainResolvedSourceBounds
-- name    : Chemotaxis_Paper3_IntervalDomainResolvedSourceBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:50:14.226412+00:00
-- url     : https://prove2.me/theorems/6d6b254f-3a44-579d-addb-0039d7bfb6f2
-- title:
--   Pointwise Neumann Resolvent Bounds for Square-Summable Sources
-- statement:
--   For real coefficients $(a_k)_{k\ge0}$, define the value and gradient reconstructions for the Neumann resolvent on $[0,1]$. With $r_k=(\mu+(k\pi)^2)^{-1}$ and $g_k=k\pi r_k$, they are
--   $$
--   V_a(x)=\sum_{k\ge0}a_kr_k\cos(k\pi x),\qquad W_a(x)=-\sum_{k\ge0}a_kg_k\sin(k\pi x).
--   $$
--   The gradient reconstruction vanishes at $x=0$ and $x=1$. For square-summable coefficients its series is summable at every $x\in\mathbb R$, and the reconstruction is additive on pairs of square-summable sequences. For every such sequence and every real $x$,
--   $$
--   |V_a(x)|\le\|r\|_{\ell^2}\|a\|_{\ell^2},\qquad |W_a(x)|\le\|g\|_{\ell^2}\|a\|_{\ell^2}.
--   $$
--
--   The reconstructions and auxiliary estimates give pointwise control of the resolved value and gradient from the size of the source coefficients while retaining the zero Neumann gradient at both endpoints.
-- source:
--   Chemotaxis/Paper3/IntervalDomainResolvedSourceBounds.lean, lines 20-243, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1c.hex_18.Def_Chemotaxis_PDE_Interval_IntervalNeumannEllipticResolverR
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
open Real
open Chemotaxis.PDE
open Chemotaxis.HeatKernelGradientEstimates
noncomputable section
/-- Value reconstruction after applying the diagonal Neumann resolvent to a
real source coefficient sequence. -/
def paper3ResolvedSourceValue
    (p : CM2Params) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, a k * intervalNeumannResolverWeight p k *
    unitIntervalCosineMode k x
/-- Gradient reconstruction after applying the same resolvent. -/
def paper3ResolvedSourceGradient
    (p : CM2Params) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, a k * intervalNeumannResolverGradWeight p k *
    (-Real.sin ((k : ℝ) * Real.pi * x))
@[simp] theorem paper3ResolvedSourceGradient_zero
    (p : CM2Params) (a : ℕ → ℝ) :
    paper3ResolvedSourceGradient p a 0 = 0 := by
  simp [paper3ResolvedSourceGradient]
@[simp] theorem paper3ResolvedSourceGradient_one
    (p : CM2Params) (a : ℕ → ℝ) :
    paper3ResolvedSourceGradient p a 1 = 0 := by
  unfold paper3ResolvedSourceGradient
  have hterm : (fun k : ℕ =>
      a k * intervalNeumannResolverGradWeight p k *
        (-Real.sin ((k : ℝ) * Real.pi * 1))) = fun _ => 0 := by
    funext k
    simp [Real.sin_nat_mul_pi]
  rw [hterm, tsum_zero]
lemma paper3ResolvedSourceGradient_series_summable
    (p : CM2Params) {a : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2) (x : ℝ) :
    Summable fun k : ℕ =>
      a k * intervalNeumannResolverGradWeight p k *
        (-Real.sin ((k : ℝ) * Real.pi * x)) := by
  let m : ℕ → ℝ := fun k =>
    intervalNeumannResolverGradWeight p k *
      (-Real.sin ((k : ℝ) * Real.pi * x))
  have hm : Summable fun k => (m k) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_
      (intervalNeumannResolverGradWeight_sq_summable p)
    intro k
    have hsin : (-Real.sin ((k : ℝ) * Real.pi * x)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_neg]
      exact Real.abs_sin_le_one _
    dsimp [m]
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hsin
  have hprod : Summable fun k : ℕ => a k * m k := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_
      ((ha.add hm).mul_left (1 / 2))
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (a k), sq_abs (m k),
      sq_nonneg (|a k| - |m k|)]
  convert hprod using 1
  funext k
  dsimp [m]
  ring
theorem paper3ResolvedSourceGradient_add
    (p : CM2Params) {a b : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2)
    (hb : Summable fun k => (b k) ^ 2) (x : ℝ) :
    paper3ResolvedSourceGradient p (fun k => a k + b k) x =
      paper3ResolvedSourceGradient p a x +
        paper3ResolvedSourceGradient p b x := by
  unfold paper3ResolvedSourceGradient
  rw [← (paper3ResolvedSourceGradient_series_summable p ha x).tsum_add
    (paper3ResolvedSourceGradient_series_summable p hb x)]
  refine tsum_congr (fun k => ?_)
  ring
/-- Arbitrary `ell^2` real source coefficients give a pointwise resolver value
bound by the `ell^2` resolvent weight. -/
theorem paper3ResolvedSourceValue_abs_le
    (p : CM2Params) {a : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2) (x : ℝ) :
    |paper3ResolvedSourceValue p a x| ≤
      Real.sqrt (∑' k : ℕ, (intervalNeumannResolverWeight p k) ^ 2) *
        Real.sqrt (∑' k : ℕ, (a k) ^ 2) := by
  let m : ℕ → ℝ := fun k =>
    intervalNeumannResolverWeight p k * unitIntervalCosineMode k x
  have hm : Summable fun k => (m k) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_
      (intervalNeumannResolverWeight_sq_summable p)
    intro k
    have hcos : (unitIntervalCosineMode k x) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact Real.abs_cos_le_one _
    dsimp [m]
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hcos
  have hCS := real_abs_tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq ha hm
  have hmWeight : Real.sqrt (∑' k : ℕ, (m k) ^ 2) ≤
      Real.sqrt (∑' k : ℕ, (intervalNeumannResolverWeight p k) ^ 2) := by
    apply Real.sqrt_le_sqrt
    refine hm.tsum_le_tsum ?_ (intervalNeumannResolverWeight_sq_summable p)
    intro k
    have hcos : (unitIntervalCosineMode k x) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact Real.abs_cos_le_one _
    dsimp [m]
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hcos
  rw [paper3ResolvedSourceValue]
  have hseries :
      (fun k : ℕ => a k * intervalNeumannResolverWeight p k *
        unitIntervalCosineMode k x) = fun k => a k * m k := by
    funext k
    dsimp [m]
    ring
  rw [hseries]
  calc
    |∑' k : ℕ, a k * m k| ≤
        Real.sqrt (∑' k : ℕ, (a k) ^ 2) *
          Real.sqrt (∑' k : ℕ, (m k) ^ 2) := hCS
    _ ≤ Real.sqrt (∑' k : ℕ, (a k) ^ 2) *
        Real.sqrt (∑' k : ℕ,
          (intervalNeumannResolverWeight p k) ^ 2) :=
      mul_le_mul_of_nonneg_left hmWeight (Real.sqrt_nonneg _)
    _ = Real.sqrt (∑' k : ℕ,
          (intervalNeumannResolverWeight p k) ^ 2) *
        Real.sqrt (∑' k : ℕ, (a k) ^ 2) := by ring
/-- Corresponding pointwise gradient bound. -/
theorem paper3ResolvedSourceGradient_abs_le
    (p : CM2Params) {a : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2) (x : ℝ) :
    |paper3ResolvedSourceGradient p a x| ≤
      Real.sqrt (∑' k : ℕ, (intervalNeumannResolverGradWeight p k) ^ 2) *
        Real.sqrt (∑' k : ℕ, (a k) ^ 2) := by
  let m : ℕ → ℝ := fun k =>
    intervalNeumannResolverGradWeight p k *
      (-Real.sin ((k : ℝ) * Real.pi * x))
  have hm : Summable fun k => (m k) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_
      (intervalNeumannResolverGradWeight_sq_summable p)
    intro k
    have hsin : (-Real.sin ((k : ℝ) * Real.pi * x)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_neg]
      exact Real.abs_sin_le_one _
    dsimp [m]
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hsin
  have hCS := real_abs_tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq ha hm
  have hmWeight : Real.sqrt (∑' k : ℕ, (m k) ^ 2) ≤
      Real.sqrt (∑' k : ℕ,
        (intervalNeumannResolverGradWeight p k) ^ 2) := by
    apply Real.sqrt_le_sqrt
    refine hm.tsum_le_tsum ?_
      (intervalNeumannResolverGradWeight_sq_summable p)
    intro k
    have hsin : (-Real.sin ((k : ℝ) * Real.pi * x)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_neg]
      exact Real.abs_sin_le_one _
    dsimp [m]
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hsin
  rw [paper3ResolvedSourceGradient]
  have hseries :
      (fun k : ℕ => a k * intervalNeumannResolverGradWeight p k *
        (-Real.sin ((k : ℝ) * Real.pi * x))) = fun k => a k * m k := by
    funext k
    dsimp [m]
    ring
  rw [hseries]
  calc
    |∑' k : ℕ, a k * m k| ≤
        Real.sqrt (∑' k : ℕ, (a k) ^ 2) *
          Real.sqrt (∑' k : ℕ, (m k) ^ 2) := hCS
    _ ≤ Real.sqrt (∑' k : ℕ, (a k) ^ 2) *
        Real.sqrt (∑' k : ℕ,
          (intervalNeumannResolverGradWeight p k) ^ 2) :=
      mul_le_mul_of_nonneg_left hmWeight (Real.sqrt_nonneg _)
    _ = Real.sqrt (∑' k : ℕ,
          (intervalNeumannResolverGradWeight p k) ^ 2) *
        Real.sqrt (∑' k : ℕ, (a k) ^ 2) := by ring
end
end Chemotaxis.Paper3
end


