-- Prove2me | solution 1 for LefebvreLemmas.geo_convex_bounded_above_const
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:17:01.886779+00:00
-- url     : https://prove2.me/submissions/6b450d5d-60a6-40a5-8e21-f94cddcc5cf5

import Mathlib

set_option autoImplicit false
theorem solution {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (M : ℝ) (hM : ∀ x, f x ≤ M) (x y : ℝ) :
    f x = f y := by
  have H (a b : ℝ) : f b ≤ f a := by
    by_contra h
    push_neg at h
    let t := (f b - f a) / (M - f a + 1)
    have hd : 0 < M - f a + 1 := by linarith [hM a]
    have ht : 0 < t := div_pos (sub_pos.mpr h) hd
    have ht₁ : t ≤ 1 := by apply (div_le_iff₀ hd).mpr; linarith [hM b]
    let z := (b-(1-t)*a)/t
    have hz : (1-t)*a+t*z = b := by dsimp [z]; field_simp; ring
    have hc := hf.2 (Set.mem_univ a) (Set.mem_univ z) (sub_nonneg.mpr ht₁) ht.le (by ring : 1-t+t = 1)
    simp only [smul_eq_mul, hz] at hc
    have he : t * (M-f a+1) = f b-f a := div_mul_cancel₀ _ hd.ne'
    nlinarith [mul_le_mul_of_nonneg_left (hM z) ht.le]
  exact le_antisymm (H y x) (H x y)
