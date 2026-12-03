-- Prove2me | solution 1 for HessianDamping.DINSC.strong_convexity_ineq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:06.160531+00:00
-- url     : https://prove2.me/submissions/8f67b090-8c11-40ea-a158-88350c63b9d8

import Definitions.hex_66.hex_43.Def_HessianDamping_DINSC_Setting

set_option autoImplicit false
open scoped InnerProductSpace
open HessianDamping.DINSC

private theorem strong_first_order
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (hf : Differentiable ℝ f) (μ : ℝ)
    (hsc : IsStronglyConvex f μ) (x y : H) :
    f x + inner ℝ (gradient f x) (y - x) + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hc := ConvexOn.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] H) hsc
  have hl : HasDerivAt (AffineMap.lineMap x y : ℝ → H) (y - x) 0 :=
    AffineMap.hasDerivAt_lineMap
  have hd : HasFDerivAt f (fderiv ℝ f x) (AffineMap.lineMap x y (0 : ℝ)) := by
    simpa using (hf x).hasFDerivAt
  have hpath := (hd.comp_hasDerivAt (0 : ℝ) hl).sub (hl.norm_sq.const_mul (μ / 2))
  have hs := hc.le_slope_of_hasDerivAt (x := (0 : ℝ)) (y := 1)
    (by simp) (by simp) (by norm_num) hpath
  simp only [Function.comp_apply, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, slope_def_field, sub_zero, div_one] at hs
  rw [← inner_gradient_left] at hs
  have hi : inner ℝ x (y - x) = inner ℝ y x - ‖x‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]
  rw [hi] at hs
  rw [norm_sub_sq_real]
  nlinarith

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (hfconv : ConvexOn ℝ Set.univ f) (hfC2 : ContDiff ℝ 2 f)
    (μ : ℝ) (hμ : 0 < μ) (hsc : IsStronglyConvex f μ)
    (xstar : H) (hxstar : ∀ y, f xstar ≤ f y) :
    ∀ y : H, f y - f xstar + μ / 2 * ‖y - xstar‖ ^ 2 ≤
      inner ℝ (gradient f y) (y - xstar) := by
  intro y
  have h := strong_first_order f (hfC2.differentiable (by norm_num)) μ hsc y xstar
  rw [norm_sub_rev xstar y, inner_sub_right] at h
  rw [inner_sub_right]
  linarith
