-- Prove2me | Definitions.hex_12.hex_f3.Def_Chemotaxis_Paper3_IntervalDomainResolvedSourceSineCoeff
-- name    : Chemotaxis_Paper3_IntervalDomainResolvedSourceSineCoeff
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:49:44.562242+00:00
-- url     : https://prove2.me/theorems/12f3b7b2-5ad7-5f46-858b-177515f5e91c
-- title:
--   Sine Coefficients of the Neumann Resolved Gradient
-- statement:
--   For every square-summable real source sequence $(a_k)_{k\ge0}$ and every $n\ge0$, the reconstructed gradient $W_a$ satisfies
--   $$
--   2\int_0^1 W_a(x)\sin(n\pi x)\,dx=-a_n\frac{n\pi}{\mu+(n\pi)^2}.
--   $$
--   This includes $n=0$, when both sides vanish. Auxiliary facts include the derivative $c$ of $x\mapsto cx$, the vanishing integral of $\cos(k\pi x)$ over $[0,1]$ for every nonzero integer $k$, and the identity $2\int_0^1\sin(n\pi x)\sin(k\pi x)\,dx=\delta_{nk}$ for $n\ge1$ and $k\ge0$. The product of the testing sine with the $k$th gradient summand is continuous and has supremum norm on $[0,1]$ at most $|a_k|k\pi/(\mu+(k\pi)^2)$.
--
--   The coefficient identity selects the diagonal derivative multiplier of the Neumann resolvent in each sine mode.
-- source:
--   Chemotaxis/Paper3/IntervalDomainResolvedSourceSineCoeff.lean, lines 14-238, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c6.hex_df.Def_Chemotaxis_Paper2_IntervalConjugateCosineSeries
import Definitions.hex_6d.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainResolvedSourceBounds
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
open Chemotaxis.IntervalConjugateCosineSeries
noncomputable section
 lemma hasDerivAt_const_mul_id_p3 (a x : ℝ) :
    HasDerivAt (fun y : ℝ => a * y) a x := by
  simpa using (hasDerivAt_id x).const_mul a
lemma intervalIntegral_cos_int_mul_pi_eq_zero_p3
    {k : ℤ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) = 0 := by
  have hk_real : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hfreq : (k : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero hk_real Real.pi_ne_zero
  let F : ℝ → ℝ := fun x =>
    Real.sin (((k : ℝ) * Real.pi) * x) / ((k : ℝ) * Real.pi)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.cos (((k : ℝ) * Real.pi) * x)) x := by
    intro x _hx
    have hsin :
        HasDerivAt
          (fun y : ℝ => Real.sin (((k : ℝ) * Real.pi) * y))
          (Real.cos (((k : ℝ) * Real.pi) * x) *
            ((k : ℝ) * Real.pi)) x :=
      (Real.hasDerivAt_sin (((k : ℝ) * Real.pi) * x)).comp x
        (hasDerivAt_const_mul_id_p3 ((k : ℝ) * Real.pi) x)
    convert hsin.div_const ((k : ℝ) * Real.pi) using 1 <;> (try rfl)
    field_simp [hfreq]
  have hint : IntervalIntegrable
      (fun x : ℝ => Real.cos (((k : ℝ) * Real.pi) * x))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) hderiv hint
  have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := by simp
  simpa [F, hsin, mul_assoc] using hftc
/-- Positive-frequency normalized sine orthogonality. -/
lemma two_mul_intervalIntegral_sin_mul_sin_p3
    (n : ℕ) (hn : n ≠ 0) (k : ℕ) :
    2 * (∫ x in (0 : ℝ)..1,
      Real.sin ((n : ℝ) * Real.pi * x) *
        Real.sin ((k : ℝ) * Real.pi * x)) =
      if k = n then 1 else 0 := by
  have htrig : ∀ x : ℝ,
      2 * (Real.sin ((n : ℝ) * Real.pi * x) *
          Real.sin ((k : ℝ) * Real.pi * x)) =
        Real.cos ((((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x) -
          Real.cos ((((n : ℤ) + (k : ℤ) : ℤ) : ℝ) * Real.pi * x) := by
    intro x
    rw [show ((((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x) =
        (n : ℝ) * Real.pi * x - (k : ℝ) * Real.pi * x by
          push_cast; ring]
    rw [show ((((n : ℤ) + (k : ℤ) : ℤ) : ℝ) * Real.pi * x) =
        (n : ℝ) * Real.pi * x + (k : ℝ) * Real.pi * x by
          push_cast; ring]
    simpa [mul_assoc] using
      Real.two_mul_sin_mul_sin
        ((n : ℝ) * Real.pi * x) ((k : ℝ) * Real.pi * x)
  have hint1 : IntervalIntegrable
      (fun x : ℝ => Real.cos
        ((((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hint2 : IntervalIntegrable
      (fun x : ℝ => Real.cos
        ((((n : ℤ) + (k : ℤ) : ℤ) : ℝ) * Real.pi * x)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hrewrite :
      2 * (∫ x in (0 : ℝ)..1,
        Real.sin ((n : ℝ) * Real.pi * x) *
          Real.sin ((k : ℝ) * Real.pi * x)) =
        (∫ x in (0 : ℝ)..1,
          Real.cos ((((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x)) -
        (∫ x in (0 : ℝ)..1,
          Real.cos ((((n : ℤ) + (k : ℤ) : ℤ) : ℝ) * Real.pi * x)) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub hint1 hint2]
    exact intervalIntegral.integral_congr (fun x _ => htrig x)
  rw [hrewrite]
  by_cases hkn : k = n
  · subst k
    simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero]
    rw [intervalIntegral.integral_const]
    have hsum : (n : ℤ) + (n : ℤ) ≠ 0 := by
      have hnpos : (0 : ℤ) < (n : ℤ) := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      omega
    rw [intervalIntegral_cos_int_mul_pi_eq_zero_p3 hsum]
    norm_num
  · rw [if_neg hkn]
    have hdiff : (n : ℤ) - (k : ℤ) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hkn)
    have hsum : (n : ℤ) + (k : ℤ) ≠ 0 := by
      have hnpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      omega
    rw [intervalIntegral_cos_int_mul_pi_eq_zero_p3 hdiff,
      intervalIntegral_cos_int_mul_pi_eq_zero_p3 hsum]
    ring
 def paper3ResolvedSinePairingTerm
    (p : CM2Params) (a : ℕ → ℝ) (n k : ℕ) : C(ℝ, ℝ) where
  toFun := fun x =>
    Real.sin ((n : ℝ) * Real.pi * x) *
      (a k * intervalNeumannResolverGradWeight p k *
        (-Real.sin ((k : ℝ) * Real.pi * x)))
  continuous_toFun := by fun_prop
 lemma paper3ResolvedSinePairingTerm_norm_le
    (p : CM2Params) (a : ℕ → ℝ) (n k : ℕ) :
    ‖(paper3ResolvedSinePairingTerm p a n k).restrict
      (⟨Set.uIcc (0 : ℝ) 1, isCompact_uIcc⟩ :
        TopologicalSpace.Compacts ℝ)‖ ≤
      |a k| * intervalNeumannResolverGradWeight p k := by
  have hB : 0 ≤ |a k| * intervalNeumannResolverGradWeight p k :=
    mul_nonneg (abs_nonneg _) (intervalNeumannResolverGradWeight_nonneg p k)
  rw [ContinuousMap.norm_le _ hB]
  rintro ⟨x, hx⟩
  simp only [ContinuousMap.restrict_apply,
    paper3ResolvedSinePairingTerm, ContinuousMap.coe_mk, Real.norm_eq_abs]
  rw [abs_mul, abs_mul, abs_mul, abs_neg]
  have hn := Real.abs_sin_le_one ((n : ℝ) * Real.pi * x)
  have hk := Real.abs_sin_le_one ((k : ℝ) * Real.pi * x)
  have hw := intervalNeumannResolverGradWeight_nonneg p k
  calc
    |Real.sin ((n : ℝ) * Real.pi * x)| *
          (|a k| * |intervalNeumannResolverGradWeight p k| *
            |Real.sin ((k : ℝ) * Real.pi * x)|) ≤
        1 * (|a k| * intervalNeumannResolverGradWeight p k * 1) := by
          rw [abs_of_nonneg hw]
          gcongr
    _ = |a k| * intervalNeumannResolverGradWeight p k := by ring
/-- The normalized sine coefficient of the resolved gradient selects exactly
the corresponding diagonal derivative multiplier. -/
theorem intervalSineInner_paper3ResolvedSourceGradient
    (p : CM2Params) {a : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2)
    (n : ℕ) :
    intervalSineInner (paper3ResolvedSourceGradient p a) n =
      -a n * intervalNeumannResolverGradWeight p n := by
  by_cases hn : n = 0
  · subst n
    simp [intervalSineInner, intervalNeumannResolverGradWeight]
  · have hprod : Summable fun k : ℕ =>
        |a k| * intervalNeumannResolverGradWeight p k := by
      have hw := intervalNeumannResolverGradWeight_sq_summable p
      refine Summable.of_nonneg_of_le
        (fun k => mul_nonneg (abs_nonneg _)
          (intervalNeumannResolverGradWeight_nonneg p k)) ?_
        ((ha.add hw).mul_left (1 / 2 : ℝ))
      intro k
      nlinarith [sq_abs (a k),
        sq_nonneg (|a k| - intervalNeumannResolverGradWeight p k)]
    have hterms : Summable fun k : ℕ =>
        ‖(paper3ResolvedSinePairingTerm p a n k).restrict
          (⟨Set.uIcc (0 : ℝ) 1, isCompact_uIcc⟩ :
            TopologicalSpace.Compacts ℝ)‖ :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _)
        (fun k => paper3ResolvedSinePairingTerm_norm_le p a n k) hprod
    unfold intervalSineInner
    rw [if_neg hn]
    unfold paper3ResolvedSourceGradient
    have hswap := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hterms
    have hpoint : (fun y : ℝ =>
        Real.sin ((n : ℝ) * Real.pi * y) *
          (∑' k : ℕ, a k * intervalNeumannResolverGradWeight p k *
            (-Real.sin ((k : ℝ) * Real.pi * y)))) =
        fun y : ℝ => ∑' k : ℕ,
          paper3ResolvedSinePairingTerm p a n k y := by
      funext y
      rw [← tsum_mul_left]
      refine tsum_congr (fun k => ?_)
      rfl
    rw [hpoint]
    rw [← hswap]
    rw [← tsum_mul_left]
    rw [tsum_eq_single n]
    · simp only [paper3ResolvedSinePairingTerm, ContinuousMap.coe_mk]
      rw [show (∫ x in (0 : ℝ)..1,
          Real.sin ((n : ℝ) * Real.pi * x) *
            (a n * intervalNeumannResolverGradWeight p n *
              -Real.sin ((n : ℝ) * Real.pi * x))) =
          -(a n * intervalNeumannResolverGradWeight p n) *
            (∫ x in (0 : ℝ)..1,
              Real.sin ((n : ℝ) * Real.pi * x) *
                Real.sin ((n : ℝ) * Real.pi * x)) by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        ring]
      have hself := two_mul_intervalIntegral_sin_mul_sin_p3 n hn n
      rw [if_pos rfl] at hself
      calc
        2 * (-(a n * intervalNeumannResolverGradWeight p n) *
            (∫ x in (0 : ℝ)..1,
              Real.sin ((n : ℝ) * Real.pi * x) *
                Real.sin ((n : ℝ) * Real.pi * x))) =
            -(a n * intervalNeumannResolverGradWeight p n) *
              (2 * (∫ x in (0 : ℝ)..1,
                Real.sin ((n : ℝ) * Real.pi * x) *
                  Real.sin ((n : ℝ) * Real.pi * x))) := by ring
        _ = -a n * intervalNeumannResolverGradWeight p n := by
          rw [hself]
          ring
    · intro k hkn
      simp only [paper3ResolvedSinePairingTerm, ContinuousMap.coe_mk]
      rw [show (∫ x in (0 : ℝ)..1,
          Real.sin ((n : ℝ) * Real.pi * x) *
            (a k * intervalNeumannResolverGradWeight p k *
              -Real.sin ((k : ℝ) * Real.pi * x))) =
          -(a k * intervalNeumannResolverGradWeight p k) *
            (∫ x in (0 : ℝ)..1,
              Real.sin ((n : ℝ) * Real.pi * x) *
                Real.sin ((k : ℝ) * Real.pi * x)) by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        ring]
      have hortho := two_mul_intervalIntegral_sin_mul_sin_p3 n hn k
      rw [if_neg hkn] at hortho
      have hzero : (∫ x in (0 : ℝ)..1,
          Real.sin ((n : ℝ) * Real.pi * x) *
            Real.sin ((k : ℝ) * Real.pi * x)) = 0 := by
        linarith
      rw [hzero]
      ring
end
end Chemotaxis.Paper3
end


