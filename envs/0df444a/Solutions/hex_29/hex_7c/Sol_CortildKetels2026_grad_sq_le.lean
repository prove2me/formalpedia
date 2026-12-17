-- Prove2me | solution 1 for CortildKetels2026.grad_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:53:07.500392+00:00
-- url     : https://prove2.me/submissions/30d83dfd-18af-4c84-aa2a-9266a404cfc9

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open scoped InnerProductSpace RealInnerProductSpace Gradient
open CortildKetels2026

namespace CortildKetels2026

theorem line_hasDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (hf : Differentiable ℝ f) (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • d)) ⟪∇ f (x + t • d), d⟫ t := by
  have hg : HasGradientAt f (∇ f (x + t • d)) (x + t • d) := (hf _).hasGradientAt
  have hF := (hasGradientAt_iff_hasFDerivAt.1 hg)
  have hl : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have := hF.comp_hasDerivAt t hl
  exact this

theorem descent_lemma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L : ℝ) (hf : LSmooth L f) (x y : E) :
    f y ≤ f x + ⟪∇ f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  set d := y - x with hd
  let φ : ℝ → ℝ := fun t => f (x + t • d) - L / 2 * ‖d‖ ^ 2 * t ^ 2 - t * ⟪∇ f x, d⟫
  have hφd : ∀ t, HasDerivAt φ (⟪∇ f (x + t • d), d⟫ - L * t * ‖d‖ ^ 2 - ⟪∇ f x, d⟫) t := by
    intro t
    have h1 := line_hasDerivAt f hf.1 x d t
    have h2 : HasDerivAt (fun t : ℝ => L / 2 * ‖d‖ ^ 2 * t ^ 2) (L * t * ‖d‖ ^ 2) t :=
      ((hasDerivAt_pow 2 t).const_mul (L / 2 * ‖d‖ ^ 2)).congr_deriv (by push_cast; ring)
    have h3 : HasDerivAt (fun t : ℝ => t * ⟪∇ f x, d⟫) ⟪∇ f x, d⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪∇ f x, d⟫
    exact (h1.sub h2).sub h3
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (fun t _ => (hφd t).continuousAt.continuousWithinAt)
    · exact (fun t _ => (hφd t).differentiableAt.differentiableWithinAt)
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hφd t).deriv]
      have hlip := hf.2 (x + t • d) x
      have hcs := real_inner_le_norm (∇ f (x + t • d) - ∇ f x) d
      rw [inner_sub_left] at hcs
      have hn : ‖x + t • d - x‖ = t * ‖d‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      rw [hn] at hlip
      have := mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
      nlinarith
  have h01 := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [φ, zero_smul, add_zero, one_smul, one_pow, mul_one, zero_mul, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, one_mul] at h01
  rw [hd, add_sub_cancel] at h01
  linarith

theorem grad_sq_le_arch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L : ℝ) (hL : 0 < L) (hf : LSmooth L f) (hb : BddBelow (Set.range f)) (x : E) :
    ‖∇ f x‖ ^ 2 ≤ 2 * L * (f x - ⨅ y, f y) := by
  have h := descent_lemma f L hf x (x - (1 / L) • ∇ f x)
  have hinf : (⨅ y, f y) ≤ f (x - (1 / L) • ∇ f x) := ciInf_le hb _
  rw [show x - (1 / L) • ∇ f x - x = -((1 / L) • ∇ f x) by abel, inner_neg_right, norm_neg,
    inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at h
  have : 1 / L * ‖∇ f x‖ ^ 2 - L / 2 * (1 / L * ‖∇ f x‖) ^ 2 = ‖∇ f x‖ ^ 2 / (2 * L) := by
    field_simp; ring
  have h2 : ‖∇ f x‖ ^ 2 / (2 * L) ≤ f x - ⨅ y, f y := by linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at h2

end CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open CortildKetels2026 in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L : ℝ) (hL : 0 < L) (hf : LSmooth L f) (hb : BddBelow (Set.range f)) (x : E) :
    ‖∇ f x‖ ^ 2 ≤ 2 * L * (f x - ⨅ y, f y) := by
  apply CortildKetels2026.grad_sq_le_arch <;> assumption
