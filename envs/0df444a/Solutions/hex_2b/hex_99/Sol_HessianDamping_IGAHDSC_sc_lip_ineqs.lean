-- Prove2me | solution 1 for HessianDamping.IGAHDSC.sc_lip_ineqs
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:02.45916+00:00
-- url     : https://prove2.me/submissions/bccabe4b-c792-4bab-8200-fcce3ecf894a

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


theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (hfC1 : ContDiff ℝ 1 f)
    (μ : ℝ) (hμ : 0 < μ) (hsc : HessianDamping.DINSC.IsStronglyConvex f μ)
    (L : ℝ) (hL : 0 < L)
    (hLip : ∀ u w : H, ‖gradient f u - gradient f w‖ ≤ L * ‖u - w‖)
    (xstar : H) (hxstar : ∀ y : H, f xstar ≤ f y)
    (x : ℕ → H) (k : ℕ) (hk : 1 ≤ k) :
    (f (x k) + inner ℝ (gradient f (x k)) (xstar - x k) +
        μ / 2 * ‖x k - xstar‖ ^ 2 ≤ f xstar) ∧
      (f (x (k + 1)) + inner ℝ (gradient f (x (k + 1))) (x k - x (k + 1)) +
        μ / 2 * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k)) ∧
      (f (x (k + 1)) + inner ℝ (gradient f (x k)) (x k - x (k + 1)) +
        (μ / 2 - L) * ‖x (k + 1) - x k‖ ^ 2 ≤
        f (x (k + 1)) + inner ℝ (gradient f (x (k + 1))) (x k - x (k + 1)) +
          μ / 2 * ‖x (k + 1) - x k‖ ^ 2) ∧
      (f (x (k + 1)) + inner ℝ (gradient f (x k)) (x k - x (k + 1)) +
        (μ / 2 - L) * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k)) := by
  have hd : Differentiable ℝ f := hfC1.differentiable (by norm_num)
  have hfirst := strong_first_order f hd μ hsc (x k) xstar
  rw [norm_sub_rev xstar (x k)] at hfirst
  have hsecond := strong_first_order f hd μ hsc (x (k + 1)) (x k)
  rw [norm_sub_rev (x k) (x (k + 1))] at hsecond
  have hinner :
      inner ℝ (gradient f (x k)) (x k - x (k + 1)) -
        inner ℝ (gradient f (x (k + 1))) (x k - x (k + 1)) ≤
        L * ‖x (k + 1) - x k‖ ^ 2 := by
    calc
      _ = inner ℝ (gradient f (x k) - gradient f (x (k + 1)))
          (x k - x (k + 1)) := by rw [inner_sub_left]
      _ ≤ ‖gradient f (x k) - gradient f (x (k + 1))‖ *
          ‖x k - x (k + 1)‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖x k - x (k + 1)‖) * ‖x k - x (k + 1)‖ :=
        mul_le_mul_of_nonneg_right (hLip _ _) (norm_nonneg _)
      _ = L * ‖x (k + 1) - x k‖ ^ 2 := by
        rw [norm_sub_rev (x k) (x (k + 1))]
        ring
  have hthird :
      f (x (k + 1)) + inner ℝ (gradient f (x k)) (x k - x (k + 1)) +
        (μ / 2 - L) * ‖x (k + 1) - x k‖ ^ 2 ≤
        f (x (k + 1)) + inner ℝ (gradient f (x (k + 1))) (x k - x (k + 1)) +
          μ / 2 * ‖x (k + 1) - x k‖ ^ 2 := by
    nlinarith [hinner]
  exact ⟨hfirst, hsecond, hthird, le_trans hthird hsecond⟩
