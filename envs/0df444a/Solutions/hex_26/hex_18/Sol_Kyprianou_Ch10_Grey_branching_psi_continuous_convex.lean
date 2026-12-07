-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_psi_continuous_convex
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:24:39.919891+00:00
-- url     : https://prove2.me/submissions/0ade81e0-641b-4d6f-9d59-8008d6bba566

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

private theorem compensated_exp_quadratic (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - 1 + x ∧ Real.exp (-x) - 1 + x ≤ x^2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-x)],?_⟩
  let f : ℝ → ℝ := fun y => y^2/2 - (Real.exp (-y) - 1 + y)
  let d : ℝ → ℝ := fun y => y + Real.exp (-y) - 1
  have hm : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc 0 x)
    · exact (by dsimp [f]; fun_prop : Continuous f).continuousOn
    · rw [interior_Icc]
      intro y hy
      have h1 := ((hasDerivAt_id y).pow 2).div_const 2
      have h2 := (((hasDerivAt_id y).neg.exp).sub_const 1).add (hasDerivAt_id y)
      have hh := h1.sub h2
      apply hh.hasDerivWithinAt.congr_deriv
      simp [d,Pi.neg_apply]
      ring
    · rw [interior_Icc]
      intro y hy
      dsimp [d]
      linarith [Real.add_one_le_exp (-y)]
  have h := hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  simp only [f, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, neg_zero, Real.exp_zero,
    sub_self, add_zero] at h
  linarith

/-- The source jump integrand admits a common second-order Lévy envelope
when the nonnegative Laplace parameter is restricted to a bounded interval. -/
private theorem jumpBound (R θ z : Time) (hθ : θ ≤ R) :
    |Mechanism.jumpIntegrand θ z| ≤ (max 1 ((R : ℝ)^2 / 2)) * min 1 ((z : ℝ)^2) := by
  have hθr : (θ : ℝ) ≤ (R : ℝ) := NNReal.coe_le_coe.mpr hθ
  have hz0 : 0 ≤ (z : ℝ) := z.coe_nonneg
  have hp : 0 ≤ (θ : ℝ) * (z : ℝ) := mul_nonneg θ.coe_nonneg hz0
  by_cases hz : z < 1
  · have hzr : (z : ℝ) < 1 := by exact_mod_cast hz
    have hzsq : (z : ℝ)^2 ≤ 1 := by nlinarith
    have he := compensated_exp_quadratic ((θ : ℝ) * z) hp
    rw [Mechanism.jumpIntegrand, neg_mul,if_pos hz,abs_of_nonneg he.1,min_eq_right hzsq]
    calc
      Real.exp (-((θ : ℝ) * z)) - 1 + (θ : ℝ) * z ≤ ((θ : ℝ) * z)^2 / 2 := he.2
      _ ≤ ((R : ℝ)^2 / 2) * (z : ℝ)^2 := by
        rw [mul_pow]
        have hsq : (θ : ℝ)^2 ≤ (R : ℝ)^2 := by nlinarith [θ.coe_nonneg, R.coe_nonneg]
        have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (z : ℝ))
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · have hzr : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (le_of_not_gt hz)
    have hzsq : (1 : ℝ) ≤ (z : ℝ)^2 := by nlinarith
    have he : Real.exp (-((θ : ℝ) * z)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)
    rw [Mechanism.jumpIntegrand, neg_mul,if_neg hz,add_zero,abs_of_nonpos (sub_nonpos.mpr he),
      min_eq_left hzsq,mul_one]
    exact (by linarith [Real.exp_nonneg (-((θ : ℝ) * z))] :
      -(Real.exp (-((θ : ℝ) * z)) - 1) ≤ 1).trans (le_max_left _ _)

private theorem jumpMeasurable (θ : Time) : Measurable (Mechanism.jumpIntegrand θ) := by
  unfold Mechanism.jumpIntegrand
  apply Measurable.add (by fun_prop)
  exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

private theorem baseEnvelope (T : Mechanism.Parameters) :
    Integrable (fun z : Time => min (1 : ℝ) ((z : ℝ)^2)) T.jumps := by
  have hm : Measurable (fun z : Time => min (1 : ℝ) ((z : ℝ)^2)) := by fun_prop
  have hn : 0 ≤ᵐ[T.jumps] (fun z : Time => min (1 : ℝ) ((z : ℝ)^2)) :=
    Eventually.of_forall fun _ => le_min zero_le_one (sq_nonneg _)
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp
  simpa [ENNReal.ofReal_pow] using T.second_order_integrable.ne

/-- The actual Lévy jump integral is finite and continuous in its
Laplace parameter under the source second-order moment hypothesis. -/
private theorem psi_continuous_and_jump_integrable (T : Mechanism.Parameters) :
    (∀ θ : Time, Integrable (Mechanism.jumpIntegrand θ) T.jumps) ∧
    Continuous (Mechanism.psi T) := by
  have henv (R : Time) :
      Integrable (fun z : Time => max 1 ((R : ℝ)^2/2) * min 1 ((z : ℝ)^2)) T.jumps :=
    (baseEnvelope T).const_mul _
  refine ⟨?_,?_⟩
  · intro θ
    exact (henv θ).mono' (jumpMeasurable θ).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using jumpBound θ θ z le_rfl)
  have hjump : Continuous (fun θ : Time => ∫ z : Time, Mechanism.jumpIntegrand θ z ∂T.jumps) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    let R : Time := θ + 1
    have hθ : θ < R := lt_add_of_pos_right _ zero_lt_one
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z : Time => max 1 ((R : ℝ)^2/2) * min 1 ((z : ℝ)^2))
    · exact Eventually.of_forall fun α => (jumpMeasurable α).aestronglyMeasurable
    · filter_upwards [gt_mem_nhds hθ] with α hα
      exact Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using jumpBound R α z hα.le
    · exact henv R
    · apply Eventually.of_forall
      intro z
      have hh : Continuous (fun α : Time => Mechanism.jumpIntegrand α z) := by
        unfold Mechanism.jumpIntegrand
        by_cases hz : z < 1 <;> simp only [hz, if_true, if_false] <;> fun_prop
      exact hh.continuousAt
  unfold Mechanism.psi
  fun_prop

/-- The actual signed branching mechanism has integrable jumps, is
continuous on its full domain, and is convex in the nonnegative
Laplace parameter. -/
theorem solution (T : Mechanism.Parameters) :
    (∀ θ : Time, Integrable (Mechanism.jumpIntegrand θ) T.jumps) ∧
    Continuous (Mechanism.psi T) ∧
    ConvexOn ℝ (Ici 0) (fun x : ℝ => Mechanism.psi T (Real.toNNReal x)) := by
  obtain ⟨hint,hcont⟩ := psi_continuous_and_jump_integrable T
  refine ⟨hint,hcont,convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hxy : 0 ≤ a*x+b*y := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  have hjump (z : Time) :
      Mechanism.jumpIntegrand (Real.toNNReal (a*x+b*y)) z ≤
        a * Mechanism.jumpIntegrand (Real.toNNReal x) z +
        b * Mechanism.jumpIntegrand (Real.toNNReal y) z := by
    have h := convexOn_exp.2
      (mem_univ ((-x) * (z : ℝ))) (mem_univ ((-y) * (z : ℝ))) ha hb hab
    simp only [smul_eq_mul] at h
    rw [show a * (-x * (z : ℝ)) + b * (-y * (z : ℝ)) =
      -(a*x+b*y) * (z : ℝ) by ring] at h
    simp only [Mechanism.jumpIntegrand, Real.coe_toNNReal _ hx0,
      Real.coe_toNNReal _ hy0, Real.coe_toNNReal _ hxy]
    by_cases hz : z < 1 <;> simp only [hz, if_true, if_false] <;> linarith
  have hI : (∫ z, Mechanism.jumpIntegrand (Real.toNNReal (a*x+b*y)) z ∂T.jumps) ≤
      a * (∫ z, Mechanism.jumpIntegrand (Real.toNNReal x) z ∂T.jumps) +
        b * (∫ z, Mechanism.jumpIntegrand (Real.toNNReal y) z ∂T.jumps) := by
    let f := Mechanism.jumpIntegrand (Real.toNNReal x)
    let g := Mechanism.jumpIntegrand (Real.toNNReal y)
    have hf : Integrable (fun z => a*f z) T.jumps := (hint _).const_mul _
    have hg : Integrable (fun z => b*g z) T.jumps := (hint _).const_mul _
    have h := integral_mono (hint (Real.toNNReal (a*x+b*y))) (hf.add hg) hjump
    change (∫ z, Mechanism.jumpIntegrand (Real.toNNReal (a*x+b*y)) z ∂T.jumps) ≤
      ∫ z, a * f z + b * g z ∂T.jumps at h
    rw [integral_add hf hg,integral_const_mul,integral_const_mul] at h
    exact h
  have hq := (convexOn_pow (𝕜 := ℝ) 2).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hq
  have hq' := mul_le_mul_of_nonneg_left hq (T.gaussianVariance.coe_nonneg)
  simp only [smul_eq_mul, Mechanism.psi, Real.coe_toNNReal _ hxy,
    Real.coe_toNNReal _ hx0, Real.coe_toNNReal _ hy0]
  have hk := congrArg (fun r : ℝ => r * (T.killing : ℝ)) hab
  linarith
