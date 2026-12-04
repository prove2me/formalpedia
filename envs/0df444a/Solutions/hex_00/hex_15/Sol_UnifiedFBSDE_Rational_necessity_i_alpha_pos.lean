-- Prove2me | solution 1 for UnifiedFBSDE.Rational.necessity_i_alpha_pos
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:50:33.124948+00:00
-- url     : https://prove2.me/submissions/a30ee058-0f65-4e8d-86f9-4ecf7a54f66a

import Mathlib
import Definitions.hex_89.hex_98.Def_UnifiedFBSDE_Rational_Setting

namespace UnifiedFBSDE.Rational

/-- Explicit constants for the decomposition (5.8). -/
theorem decomp58_explicit (c : Coeffs) (hσ : c.σ₃ ≠ 0) :
    c.IsDecomp58 ((c.b₃ + c.f₃ * c.σ₃) * (c.σ₁ * c.σ₃ + c.σ₂) / c.σ₃ ^ 4)
      (-(c.b₃ * c.σ₁ * c.σ₃ + c.b₃ * c.σ₂ - c.f₁ * c.σ₃ ^ 3 + c.f₃ * c.σ₁ * c.σ₃ ^ 2
          + c.f₃ * c.σ₂ * c.σ₃) / c.σ₃ ^ 3)
      (-(-c.b₁ * c.σ₃ ^ 2 + c.b₃ * c.σ₁ * c.σ₃ + c.b₃ * c.σ₂ - c.f₂ * c.σ₃ ^ 2
          + c.f₃ * c.σ₂ * c.σ₃) / c.σ₃ ^ 2) := by
  intro y hy
  rw [show 1 / c.σ₃ - y = (1 - c.σ₃ * y) / c.σ₃ by field_simp]
  unfold Coeffs.F
  generalize hD : 1 - c.σ₃ * y = D at hy ⊢
  obtain rfl : y = (1 - D) / c.σ₃ := by rw [← hD]; field_simp; ring
  field_simp
  ring

/-- For `y` on the same side of the pole as `h`, `1 − σ₃ y ≠ 0`. -/
theorem one_sub_ne_zero_of_lt (c : Coeffs) (hσ : c.σ₃ ≠ 0) {y : ℝ} (hy : y < 1 / c.σ₃) :
    1 - c.σ₃ * y ≠ 0 := by
  have h3 : 1 - c.σ₃ * y = c.σ₃ * (1 / c.σ₃ - y) := by field_simp
  rw [h3]
  exact mul_ne_zero hσ (by linarith)

/-- `F` is continuous on any set strictly below the pole `1/σ₃`. -/
theorem continuousOn_F_of_lt (c : Coeffs) (hσ : c.σ₃ ≠ 0) {s : Set ℝ}
    (hs : ∀ y ∈ s, y < 1 / c.σ₃) : ContinuousOn c.F s := by
  unfold Coeffs.F
  apply ContinuousOn.add (by fun_prop)
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro y hy
  exact one_sub_ne_zero_of_lt c hσ (hs y hy)

end UnifiedFBSDE.Rational

open UnifiedFBSDE.Rational in
theorem solution (c : Coeffs) (h : ℝ) (hσ : c.σ₃ ≠ 0) (hh : h < 1 / c.σ₃)
    (hFh : c.F h ≤ 0) (hα : 0 < c.α₃) :
    ∃ l : ℝ, l ≤ h ∧ c.F l = 0 := by
  have hdec := decomp58_explicit c hσ
  set α₀ := (c.b₃ + c.f₃ * c.σ₃) * (c.σ₁ * c.σ₃ + c.σ₂) / c.σ₃ ^ 4
  set α₁ := -(c.b₃ * c.σ₁ * c.σ₃ + c.b₃ * c.σ₂ - c.f₁ * c.σ₃ ^ 3 + c.f₃ * c.σ₁ * c.σ₃ ^ 2
          + c.f₃ * c.σ₂ * c.σ₃) / c.σ₃ ^ 3
  set α₂ := -(-c.b₁ * c.σ₃ ^ 2 + c.b₃ * c.σ₁ * c.σ₃ + c.b₃ * c.σ₂ - c.f₂ * c.σ₃ ^ 2
          + c.f₃ * c.σ₂ * c.σ₃) / c.σ₃ ^ 2
  set a := 1 / c.σ₃
  set K := α₁ - |α₀| / (a - h)
  have hah : 0 < a - h := by linarith
  -- Lower bound by a quadratic below `h`.
  have hlow : ∀ y, y ≤ h → c.α₃ * y ^ 2 + α₂ * y + K ≤ c.F y := by
    intro y hy
    rw [hdec y (one_sub_ne_zero_of_lt c hσ (by linarith))]
    have hay : a - h ≤ a - y := by linarith
    have hb : |α₀ / (a - y)| ≤ |α₀| / (a - h) := by
      rw [abs_div, abs_of_pos (by linarith : 0 < a - y)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hah hay
    have := neg_abs_le (α₀ / (a - y))
    simp only [K, Coeffs.α₃] at *
    linarith
  set t := (|α₂| + |K|) / c.α₃ + 1
  set y₀ := min h (-t)
  have ht1 : 1 ≤ t := by
    have : 0 ≤ (|α₂| + |K|) / c.α₃ := by positivity
    linarith
  have hy₀h : y₀ ≤ h := min_le_left _ _
  have hy₀t : y₀ ≤ -t := min_le_right _ _
  have hpos : 0 < c.F y₀ := by
    refine lt_of_lt_of_le ?_ (hlow y₀ hy₀h)
    set u := -y₀
    have hut : t ≤ u := by simp only [u]; linarith
    have hu1 : 1 ≤ u := le_trans ht1 hut
    have hmain : |α₂| + |K| + c.α₃ ≤ c.α₃ * u := by
      have : (|α₂| + |K|) / c.α₃ * c.α₃ = |α₂| + |K| := div_mul_cancel₀ _ hα.ne'
      nlinarith
    have e : y₀ = -u := by simp [u]
    rw [e]
    have h1 := neg_abs_le α₂
    have h2 := neg_abs_le K
    have h3 := le_abs_self α₂
    nlinarith [mul_le_mul_of_nonneg_left hu1 (abs_nonneg K)]
  have hcont : ContinuousOn c.F (Set.Icc y₀ h) :=
    continuousOn_F_of_lt c hσ (fun y hy => lt_of_le_of_lt hy.2 hh)
  obtain ⟨l, hl, hFl⟩ :=
    intermediate_value_Icc' hy₀h hcont ⟨hFh, hpos.le⟩
  exact ⟨l, hl.2, hFl⟩
