-- Prove2me | solution 1 for ExtraConsensus.Sublinear.eq_3_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:46:33.925519+00:00
-- url     : https://prove2.me/submissions/6b78d214-8b8b-41ba-af1a-a855029d6857

import Mathlib
import Definitions.hex_58.hex_07.Def_ExtraConsensus_Sublinear_Model

open ExtraConsensus.Sublinear

section CoCoercive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma cc_hasDerivAt {g : E → ℝ} (hg : Differentiable ℝ g) (x y : E) (t : ℝ) :
    HasDerivAt (fun s => g (AffineMap.lineMap x y s))
      (inner ℝ (gradient g (AffineMap.lineMap x y t)) (y - x)) t := by
  have h := (hg (AffineMap.lineMap x y t)).hasFDerivAt.comp_hasDerivAt t
    (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t))
  rw [inner_gradient_left]
  exact h

lemma cc_first_order {g : E → ℝ} (hc : ConvexOn ℝ Set.univ g) (hg : Differentiable ℝ g)
    (x y : E) : g x + inner ℝ (gradient g x) (y - x) ≤ g y := by
  have hconv : ConvexOn ℝ Set.univ (g ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)) := by
    simpa using hc.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)
  have h := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
    (cc_hasDerivAt hg x y 0)
  simp only [slope_def_field, Function.comp_apply, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, sub_zero, div_one] at h
  linarith

lemma cc_descent {g : E → ℝ} {L : ℝ} (hg : Differentiable ℝ g)
    (hL : ∀ a b, ‖gradient g a - gradient g b‖ ≤ L * ‖a - b‖) (x y : E) :
    g y ≤ g x + inner ℝ (gradient g x) (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  set d := y - x
  let ψ : ℝ → ℝ := fun t => g (AffineMap.lineMap x y t) - t * inner ℝ (gradient g x) d
    - L / 2 * t ^ 2 * ‖d‖ ^ 2
  have hψ : ∀ t, HasDerivAt ψ (inner ℝ (gradient g (AffineMap.lineMap x y t)) d
      - inner ℝ (gradient g x) d - L * t * ‖d‖ ^ 2) t := by
    intro t
    have h1 := cc_hasDerivAt hg x y t
    have h2 := (hasDerivAt_id t).mul_const (inner ℝ (gradient g x) d)
    have h3 := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2)
    refine HasDerivAt.congr_deriv ((h1.sub h2).sub h3) ?_
    rw [show y - x = d from rfl, show (2 : ℕ) - 1 = 1 from rfl]
    push_cast
    ring
  have hanti : AntitoneOn ψ (Set.Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ => (hψ t).continuousAt.continuousWithinAt)
      (fun t _ => (hψ t).hasDerivWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have hsub : AffineMap.lineMap x y t - x = t • d := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
    have hcs := real_inner_le_norm (gradient g (AffineMap.lineMap x y t) - gradient g x) d
    have hl := hL (AffineMap.lineMap x y t) x
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1.le] at hl
    rw [inner_sub_left] at hcs
    have := mul_le_mul_of_nonneg_right hl (norm_nonneg d)
    nlinarith
  have := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [ψ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at this
  linarith

lemma cc_key {g : E → ℝ} {L : ℝ} (hLpos : 0 < L) (hc : ConvexOn ℝ Set.univ g)
    (hg : Differentiable ℝ g)
    (hL : ∀ a b, ‖gradient g a - gradient g b‖ ≤ L * ‖a - b‖) (a b : E) :
    g a + inner ℝ (gradient g a) (b - a)
      + 1 / (2 * L) * ‖gradient g b - gradient g a‖ ^ 2 ≤ g b := by
  set w := gradient g b - gradient g a with hw
  set y := b - (1 / L) • w
  have h1 := cc_first_order hc hg a y
  have h2 := cc_descent hg hL b y
  have e1 : y - a = (b - a) - (1 / L) • w := by simp [y]; abel
  have e2 : y - b = -((1 / L) • w) := by simp [y]
  rw [e1, inner_sub_right, inner_smul_right] at h1
  rw [e2, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity)] at h2
  have hww : inner ℝ (gradient g b) w - inner ℝ (gradient g a) w = ‖w‖ ^ 2 := by
    rw [← inner_sub_left, ← hw, real_inner_self_eq_norm_sq]
  have h3 : 1 / L * inner ℝ (gradient g b) w - 1 / L * inner ℝ (gradient g a) w =
      1 / L * ‖w‖ ^ 2 := by rw [← mul_sub, hww]
  have h4 : 1 / L * ‖w‖ ^ 2 = 2 * (1 / (2 * L) * ‖w‖ ^ 2) := by field_simp
  have : L / 2 * (1 / L * ‖w‖) ^ 2 = 1 / (2 * L) * ‖w‖ ^ 2 := by field_simp
  linarith

lemma cc_cocoercive {g : E → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hc : ConvexOn ℝ Set.univ g)
    (hg : Differentiable ℝ g)
    (hL : ∀ a b, ‖gradient g a - gradient g b‖ ≤ L * ‖a - b‖) (a b : E) :
    inner ℝ (gradient g a - gradient g b) (gradient g a - gradient g b) ≤
      L * inner ℝ (a - b) (gradient g a - gradient g b) := by
  rw [real_inner_self_eq_norm_sq]
  rcases hL0.eq_or_lt with h0 | hpos
  · have := hL a b
    rw [← h0, zero_mul] at this
    have : ‖gradient g a - gradient g b‖ = 0 := le_antisymm this (norm_nonneg _)
    rw [this, ← h0]; simp
  · have k1 := cc_key hpos hc hg hL a b
    have k2 := cc_key hpos hc hg hL b a
    have hn : ‖gradient g a - gradient g b‖ = ‖gradient g b - gradient g a‖ := norm_sub_rev _ _
    have hi : inner ℝ (a - b) (gradient g a - gradient g b) =
        -(inner ℝ (gradient g a) (b - a) + inner ℝ (gradient g b) (a - b)) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_comm a, real_inner_comm b]; ring
    rw [hi, hn]
    have hs : 1 / L * ‖gradient g b - gradient g a‖ ^ 2 ≤
        -(inner ℝ (gradient g a) (b - a) + inner ℝ (gradient g b) (a - b)) := by
      have h5 : 1 / L * ‖gradient g b - gradient g a‖ ^ 2 =
          1 / (2 * L) * ‖gradient g b - gradient g a‖ ^ 2 +
            1 / (2 * L) * ‖gradient g b - gradient g a‖ ^ 2 := by field_simp; ring
      rw [hn] at k2
      linarith
    have := mul_le_mul_of_nonneg_left hs hpos.le
    rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at this
    exact this

end CoCoercive

theorem solution {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) (Lf α : ℝ)
    (hA2 : ConvexLipschitzGrad f Lf) (hα0 : 0 < α) :
    ∀ a b : Stack n p,
      2 * α * frob (gradF f a - gradF f b) (gradF f a - gradF f b) ≤
        2 * α * Lf * frob (a - b) (gradF f a - gradF f b) := by
  intro a b
  rw [mul_assoc (2 * α)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [frob, gradF, Pi.sub_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    cc_cocoercive hA2.Lf_nonneg (hA2.convex i) (hA2.differentiable i) (hA2.lipschitz i) _ _
