-- Prove2me | Definitions.hex_e3.hex_4e.Def_Chemotaxis_Paper1_Lemma53Full
-- name    : Chemotaxis_Paper1_Lemma53Full
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:30.538129+00:00
-- url     : https://prove2.me/theorems/e34ee925-b506-5000-ab26-ecfcc7534027
-- title:
--   Exponential integral kernels and global norm estimates
-- statement:
--   For $a\in\mathbb R$ the definitions introduce one symmetric and two oppositely oriented one-sided kernels on $\mathbb R^2$.
--   $$
--   K_a(x,y)=\frac a2 e^{-a|x-y|},\qquad K_a^-(x,y)=a e^{-a(x-y)}\mathbf 1_{\{y<x\}},\qquad K_a^+(x,y)=K_a^-(y,x).
--   $$
--   The auxiliary kernel estimate gives an $L^2(\mathbb R)$ contraction for a jointly measurable nonnegative kernel with integrable rows and columns of unit mass, subject to the integrability hypotheses for the operator. A separate global inequality applies when $f^2$, $g^2$, and $|fg|$ are integrable on $\mathbb R$.
--   $$
--   \left(\int_{\mathbb R}|fg|\right)^2\le\left(\int_{\mathbb R} f^2\right)\left(\int_{\mathbb R} g^2\right).
--   $$
--   The auxiliary power estimate holds for $\gamma\ge1$, $M\ge0$, and $s,t\in[0,M]$.
--   $$
--   |s^\gamma-t^\gamma|\le\gamma M^{\gamma-1}|s-t|.
--   $$
--
--   The kernel estimate controls the integral operator in $L^2$, while the product and power estimates control global products and differences of powers on a bounded nonnegative range.
-- source:
--   Chemotaxis/Paper1/Lemma53Full.lean, lines 14-438, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
lemma sq_integral_abs_mul_le_global
    {f g : ℝ → ℝ}
    (hf_sq : Integrable (fun y => f y ^ 2))
    (hg_sq : Integrable (fun y => g y ^ 2))
    (hfg : Integrable (fun y => |f y * g y|)) :
    (∫ y : ℝ, |f y * g y|) ^ 2 ≤
      (∫ y : ℝ, f y ^ 2) * (∫ y : ℝ, g y ^ 2) := by
  set A := ∫ y : ℝ, f y ^ 2 with hA_def
  set B := ∫ y : ℝ, |f y * g y| with hB_def
  set C := ∫ y : ℝ, g y ^ 2 with hC_def
  have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ => abs_nonneg _
  have hC_nn : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  suffices hdisc : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C by
    by_cases hC_pos : 0 < C
    · have h := hdisc (B / C)
      nlinarith [sq_nonneg (B - B / C * C), div_mul_cancel₀ B (ne_of_gt hC_pos)]
    · have hC0 : C = 0 := le_antisymm (not_lt.mp hC_pos) hC_nn
      rw [hC0, mul_zero]
      suffices hB0 : B = 0 by rw [hB0]; simp
      by_contra hBne
      have hBp : 0 < B := hB_nn.lt_of_ne' hBne
      have h := hdisc ((A + 1) / (2 * B))
      have h2B_ne : (2 : ℝ) * B ≠ 0 := by positivity
      nlinarith [div_mul_cancel₀ (A + 1) h2B_ne]
  intro t
  have h_integrand_eq : ∀ y,
      (|f y| - t * |g y|) ^ 2 =
        f y ^ 2 + (-(2 * t) * |f y * g y| + t ^ 2 * g y ^ 2) := by
    intro y
    rw [abs_mul]
    nlinarith [sq_abs (f y), sq_abs (g y)]
  have h_int_sq : Integrable (fun y => (|f y| - t * |g y|) ^ 2) := by
    refine (hf_sq.add ((hfg.const_mul (-(2 * t))).add
      (hg_sq.const_mul (t ^ 2)))).congr ?_
    exact Filter.Eventually.of_forall fun y => (h_integrand_eq y).symm
  have h_nonneg : 0 ≤ ∫ y : ℝ, (|f y| - t * |g y|) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have h_integral_eq :
      (∫ y : ℝ, (|f y| - t * |g y|) ^ 2) =
        A - 2 * t * B + t ^ 2 * C := by
    have hsum_int := (hfg.const_mul (-(2 * t))).add (hg_sq.const_mul (t ^ 2))
    rw [integral_congr_ae (Filter.Eventually.of_forall h_integrand_eq)]
    calc
      (∫ y : ℝ, f y ^ 2 + (-(2 * t) * |f y * g y| + t ^ 2 * g y ^ 2)) =
          (∫ y : ℝ, f y ^ 2) +
            ∫ y : ℝ, (-(2 * t) * |f y * g y| + t ^ 2 * g y ^ 2) :=
        integral_add hf_sq hsum_int
      _ = (∫ y : ℝ, f y ^ 2) +
            ((∫ y : ℝ, -(2 * t) * |f y * g y|) +
              ∫ y : ℝ, t ^ 2 * g y ^ 2) := by
        rw [integral_add (hfg.const_mul (-(2 * t))) (hg_sq.const_mul (t ^ 2))]
      _ = A - 2 * t * B + t ^ 2 * C := by
        rw [integral_const_mul, integral_const_mul]
        simp only [hA_def, hB_def, hC_def]
        ring
  rw [h_integral_eq] at h_nonneg
  exact h_nonneg
/-- A nonnegative doubly-stochastic integral kernel is an `L²` contraction.
This is the continuous Schur/Jensen estimate used by the two-sided and
one-sided exponential Green kernels in Lemma 5.3. -/
theorem markovKernel_l2_contraction
    (K : ℝ → ℝ → ℝ) (q : ℝ → ℝ)
    (hK_meas : Measurable (Function.uncurry K))
    (hK_nn : ∀ x y, 0 ≤ K x y)
    (hrow_int : ∀ x, Integrable (K x))
    (hrow_mass : ∀ x, ∫ y : ℝ, K x y = 1)
    (hcol_int : ∀ y, Integrable (fun x => K x y))
    (hcol_mass : ∀ y, ∫ x : ℝ, K x y = 1)
    (hq_meas : Measurable q)
    (hq_sq : Integrable (fun y => q y ^ 2)) :
    Integrable (fun x => (∫ y : ℝ, K x y * |q y|) ^ 2) ∧
      (∫ x : ℝ, (∫ y : ℝ, K x y * |q y|) ^ 2) ≤
        ∫ y : ℝ, q y ^ 2 := by
  let J : ℝ × ℝ → ℝ := fun z => K z.1 z.2 * q z.2 ^ 2
  have hJ_meas : Measurable J := by
    dsimp [J]
    fun_prop
  have hJ_int : Integrable J (volume.prod volume) := by
    refine (integrable_prod_iff' hJ_meas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun y => by
        have heq : (fun x => J (x, y)) = fun x => q y ^ 2 * K x y := by
          funext x
          dsimp [J]
          ring
        rw [heq]
        exact (hcol_int y).const_mul (q y ^ 2)
    · have heq :
          (fun y => ∫ x : ℝ, ‖J (x, y)‖) = fun y => q y ^ 2 := by
        funext y
        have hnorm : (fun x => ‖J (x, y)‖) = fun x => q y ^ 2 * K x y := by
          funext x
          rw [Real.norm_eq_abs, abs_of_nonneg]
          · dsimp [J]
            ring
          · exact mul_nonneg (hK_nn x y) (sq_nonneg _)
        rw [hnorm, integral_const_mul, hcol_mass]
        ring
      rw [heq]
      exact hq_sq
  let T : ℝ → ℝ := fun x => ∫ y : ℝ, K x y * |q y|
  let R : ℝ → ℝ := fun x => ∫ y : ℝ, J (x, y)
  have hT_strong : StronglyMeasurable T := by
    apply StronglyMeasurable.integral_prod_right
    have : Measurable
        (Function.uncurry (fun x y => K x y * |q y|)) := by
      fun_prop
    exact this.stronglyMeasurable
  have hR_int : Integrable R := by
    exact hJ_int.integral_prod_left
  have hpoint : ∀ᵐ x : ℝ, T x ^ 2 ≤ R x := by
    filter_upwards [hJ_int.prod_right_ae] with x hx
    let f : ℝ → ℝ := fun y => Real.sqrt (K x y)
    let g : ℝ → ℝ := fun y => Real.sqrt (K x y) * |q y|
    have hf_sq : Integrable (fun y => f y ^ 2) := by
      refine (hrow_int x).congr (Filter.Eventually.of_forall fun y => ?_)
      dsimp [f]
      exact (Real.sq_sqrt (hK_nn x y)).symm
    have hg_sq : Integrable (fun y => g y ^ 2) := by
      refine hx.congr (Filter.Eventually.of_forall fun y => ?_)
      dsimp [g, J]
      rw [mul_pow, Real.sq_sqrt (hK_nn x y), sq_abs]
    have hf_mem : MemLp f 2 volume :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 hf_sq
    have hg_mem : MemLp g 2 volume :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 hg_sq
    have hfg : Integrable (fun y => |f y * g y|) := by
      have hmul : Integrable (f * g) := hf_mem.integrable_mul hg_mem
      simpa [Pi.mul_apply, Real.norm_eq_abs] using hmul.norm
    have hcs := sq_integral_abs_mul_le_global hf_sq hg_sq hfg
    have hleft : (∫ y : ℝ, |f y * g y|) = T x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        dsimp [f, g, T]
        rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hK_nn x y)]
        exact abs_of_nonneg (mul_nonneg (hK_nn x y) (abs_nonneg _))
    have hfirst : (∫ y : ℝ, f y ^ 2) = 1 := by
      have heq : (fun y => f y ^ 2) = K x := by
        funext y
        dsimp [f]
        exact Real.sq_sqrt (hK_nn x y)
      rw [heq, hrow_mass]
    have hsecond : (∫ y : ℝ, g y ^ 2) = R x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        dsimp [g, R, J]
        rw [mul_pow, Real.sq_sqrt (hK_nn x y), sq_abs]
    rw [hleft, hfirst, one_mul, hsecond] at hcs
    exact hcs
  have hT_sq_int : Integrable (fun x => T x ^ 2) := by
    refine hR_int.mono' (hT_strong.pow 2).aestronglyMeasurable ?_
    filter_upwards [hpoint] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  have hmain : (∫ x : ℝ, T x ^ 2) ≤ ∫ x : ℝ, R x :=
    integral_mono_ae hT_sq_int hR_int hpoint
  have hR_eq : (∫ x : ℝ, R x) = ∫ y : ℝ, q y ^ 2 := by
    dsimp [R]
    rw [integral_integral_swap hJ_int]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      change (∫ x : ℝ, J (x, y)) = q y ^ 2
      have heq : (fun x => J (x, y)) = fun x => q y ^ 2 * K x y := by
        funext x
        dsimp [J]
        ring
      rw [heq, integral_const_mul, hcol_mass]
      ring
  rw [hR_eq] at hmain
  exact ⟨by simpa [T] using hT_sq_int, by simpa [T] using hmain⟩
def laplaceMarkovKernel (a : ℝ) (x y : ℝ) : ℝ :=
  a / 2 * Real.exp (-a * |x - y|)
def leftExpMarkovKernel (a : ℝ) (x y : ℝ) : ℝ :=
  if y < x then a * Real.exp (-a * (x - y)) else 0
def rightExpMarkovKernel (a : ℝ) (x y : ℝ) : ℝ :=
  leftExpMarkovKernel a y x
lemma abs_rpow_sub_rpow_le_of_mem_Icc
    {gamma M a b : ℝ} (hgamma : 1 ≤ gamma) (hM : 0 ≤ M)
    (ha : a ∈ Set.Icc (0 : ℝ) M) (hb : b ∈ Set.Icc (0 : ℝ) M) :
    |a ^ gamma - b ^ gamma| ≤ gamma * M ^ (gamma - 1) * |a - b| := by
  have hLip := rpow_m_lipschitz_on_Icc hgamma hM
  have h := hLip.dist_le_mul a ha b hb
  have hL_nn : 0 ≤ rpowLip gamma M := rpowLip_nonneg hgamma hM
  have hcoe : ((Real.toNNReal (rpowLip gamma M) : NNReal) : ℝ) =
      rpowLip gamma M := Real.coe_toNNReal _ hL_nn
  rw [hcoe] at h
  simpa [rpowLip, Real.dist_eq] using h
end Chemotaxis.Paper1
end
end


