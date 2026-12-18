-- Prove2me | solution 1 for SFTvsICL.proposition_g_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:14:15.085543+00:00
-- url     : https://prove2.me/submissions/4ad905c4-5c13-4a40-96c9-2325b0a2a68e

import Mathlib

open Set

theorem solution (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hB2 : B < 2) :
    let f : ℝ → ℝ := fun x => (A - x + B * x) ^ 2 / (A * B ^ 2 * x)
    StrictAntiOn f (Ioc 0 A) ∧ f A = 1 ∧ IsMinOn f (Ioc 0 A) A := by
  intro f
  have anti : StrictAntiOn f (Ioc 0 A) := by
    rintro x ⟨hx,_⟩ y ⟨hy,hyA⟩ hxy
    have h₁ : (B-1)^2 < 1 := by nlinarith
    have h₂ : x*y ≤ A^2 := by nlinarith [mul_le_mul_of_nonneg_right hxy.le hy.le, pow_le_pow_left₀ hy.le hyA 2]
    have h₃ := mul_lt_of_lt_one_left (mul_pos hx hy) h₁
    unfold f
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have fact := mul_pos (mul_pos (show 0 < A * B^2 by positivity) (sub_pos.mpr hxy))
      (sub_pos.mpr (h₃.trans_le h₂))
    linarith only [fact]
  refine ⟨anti, by unfold f; field_simp; ring, ?_⟩
  exact fun x hx => anti.antitoneOn hx ⟨hA,le_rfl⟩ hx.2
