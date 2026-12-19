-- Prove2me | solution 1 for ChoresWMMS.alpha_star_minimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:37:33.838217+00:00
-- url     : https://prove2.me/submissions/a48336d2-f513-4811-8729-4d05ef76991a

import Theorems.hex_12.hex_3f.Thm_ChoresWMMS_alpha_fixed_rho_minimum
import Theorems.hex_5a.hex_59.Thm_ChoresWMMS_reduced_alpha_minimizer

open Real

namespace ChoresWMMS.L41M

noncomputable def α (ρ r : ℝ) : ℝ := ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)

noncomputable def h (x : ℝ) : ℝ := (1 + x) * Real.exp ((2 + Real.log x) / x - 1)

lemma alpha_eq (ρ r : ℝ) (hρ : 0 < ρ) :
    α ρ r = ρ + (1 + Real.log (ρ * (r / ρ) / ρ)) / ((1 + Real.log ρ) / ρ - 1 / (ρ * (r / ρ))) := by
  unfold α
  rw [mul_div_cancel₀ _ hρ.ne']

/-- For `ρ ≥ e`, `α(ρ, r) ≥ ρ + e`. -/
lemma alpha_large {ρ r : ℝ} (h1 : Real.exp 1 ≤ ρ) (h2 : ρ < r) : ρ + Real.exp 1 ≤ α ρ r := by
  have he : 1 < Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
  have hρ0 : 0 < ρ := by linarith
  have hlρ : 1 ≤ Real.log ρ := by rw [Real.le_log_iff_exp_le hρ0]; exact h1
  set x := r / ρ with hx
  have hx1 : 1 < x := by rw [hx, lt_div_iff₀ hρ0]; linarith
  have hx0 : 0 < x := by linarith
  have hr : r = ρ * x := by rw [hx]; field_simp
  have hk : 0 < (1 + Real.log ρ) * x - 1 := by nlinarith
  have e2 : (1 + Real.log ρ) / ρ - 1 / r = ((1 + Real.log ρ) * x - 1) / (ρ * x) := by
    rw [hr]; field_simp
  have hβ : (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)
      = ρ * (x * (1 + Real.log x) / ((1 + Real.log ρ) * x - 1)) := by
    rw [e2, ← hx]; field_simp
  -- x(1+ln x) ≥ ((1+lnρ)x - 1)/lnρ
  have hxl : x - 1 ≤ x * Real.log x := by
    have := Real.one_sub_inv_le_log_of_pos hx0
    have e : x * (1 - x⁻¹) = x - 1 := by field_simp
    nlinarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  have hg : 1 / Real.log ρ ≤ x * (1 + Real.log x) / ((1 + Real.log ρ) * x - 1) := by
    rw [div_le_div_iff₀ (by linarith) hk]
    nlinarith [mul_le_mul_of_nonneg_left hlρ (mul_nonneg hx0.le hlogx)]
  -- ρ / log ρ ≥ e
  have hρe : Real.exp 1 ≤ ρ * (1 / Real.log ρ) := by
    have hl : Real.log (ρ / Real.exp 1) ≤ ρ / Real.exp 1 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hρ0 (Real.exp_pos 1))
    rw [Real.log_div hρ0.ne' (Real.exp_pos 1).ne', Real.log_exp] at hl
    have hl' : Real.log ρ ≤ ρ / Real.exp 1 := by linarith
    rw [mul_one_div, le_div_iff₀ (by linarith)]
    rw [le_div_iff₀ (Real.exp_pos 1)] at hl'
    linarith
  unfold α
  rw [hβ]
  have := mul_le_mul_of_nonneg_left hg hρ0.le
  linarith

end ChoresWMMS.L41M

open ChoresWMMS.L41M

theorem solution :
    ∃ ρs rs : ℝ, 1 < ρs ∧ ρs < rs ∧
      (∀ ρ r : ℝ, 1 < ρ → ρ < r →
        ρs + (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) ≤
          ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)) ∧
      ρs + (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) =
        (1 + rs / ρs) * Real.exp ((2 + Real.log (rs / ρs)) / (rs / ρs) - 1) ∧
      (rs / ρs) ^ 2 = (1 + rs / ρs) * (1 + Real.log (rs / ρs)) := by
  obtain ⟨xs, hxs2, hxs3, hk, _huniq, hmin⟩ := ChoresWMMS.reduced_alpha_minimizer
  have hxs0 : 0 < xs := by linarith
  set ρs := Real.exp ((2 + Real.log xs) / xs - 1) with hρs
  have hlogρs : Real.log ρs = (2 + Real.log xs) / xs - 1 := Real.log_exp _
  have hρs0 : 0 < ρs := Real.exp_pos _
  -- 2 + log xs > xs
  have hlx : xs < 2 + Real.log xs := by
    have hl2 := Real.log_two_gt_d9
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < xs / 2 by linarith)
    rw [Real.log_div hxs0.ne' (by norm_num), inv_div] at h
    have e : xs * (2 / xs) = 2 := by field_simp
    have : xs * (1 - 2 / xs) ≤ xs * (Real.log xs - Real.log 2) := mul_le_mul_of_nonneg_left h hxs0.le
    nlinarith [mul_nonneg (show 0 ≤ xs - 2 by linarith) (show 0 ≤ 3 - xs by linarith)]
  have hρs1 : 1 < ρs := by
    have hp : 0 < (2 + Real.log xs) / xs - 1 := by rw [sub_pos, lt_div_iff₀ hxs0]; linarith
    have := Real.exp_lt_exp.mpr hp
    rw [Real.exp_zero] at this
    exact this
  have hρse : ρs < Real.exp 1 := by
    rw [hρs]
    apply Real.exp_lt_exp.mpr
    have := Real.log_le_sub_one_of_pos hxs0
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hxs0]; linarith
  have hcritxs : xs * (1 + Real.log ρs) = 2 + Real.log xs := by
    rw [hlogρs]; field_simp; ring
  have hxsdiv : ρs * xs / ρs = xs := by field_simp
  -- value at (ρs, ρs xs)
  obtain ⟨x0, hx01, hx0c, hx0u, hx0v, _⟩ := ChoresWMMS.alpha_fixed_rho_minimum ρs hρs1 hρse
  have hx0eq : xs = x0 := hx0u xs (by linarith) hcritxs
  subst hx0eq
  have hval : α ρs (ρs * xs) = h xs := by
    unfold α h
    rw [hx0v, hρs]; ring
  -- general lower bound h xs ≤ α ρ r
  have hle : ∀ ρ r : ℝ, 1 < ρ → ρ < r → h xs ≤ α ρ r := by
    intro ρ r hρ hρr
    have hρ0 : 0 < ρ := by linarith
    rcases lt_or_ge ρ (Real.exp 1) with hρe | hρe
    · obtain ⟨y0, hy01, hy0c, _, _, hy0min⟩ := ChoresWMMS.alpha_fixed_rho_minimum ρ hρ hρe
      have hx : 1 < r / ρ := by rw [lt_div_iff₀ hρ0]; linarith
      have hb := hy0min (r / ρ) hx
      rw [← alpha_eq ρ r hρ0] at hb
      have hy00 : 0 < y0 := by linarith
      have hρexp : ρ = Real.exp ((2 + Real.log y0) / y0 - 1) := by
        rw [← Real.exp_log hρ0]; congr 1
        field_simp; linarith
      have hhy : h y0 = ρ * (1 + y0) := by unfold h; rw [← hρexp]; ring
      have hm : h xs ≤ h y0 := by
        rcases eq_or_ne y0 xs with e | e
        · rw [e]
        · exact (hmin y0 hy01 e).le
      linarith
    · have hb := alpha_large hρe hρr
      -- h xs < h 4 ≤ 5 < 2e ≤ ρ + e
      have h4 : h xs ≤ h 4 := (hmin 4 (by norm_num) (by linarith)).le
      have h4le : h 4 ≤ 5 := by
        unfold h
        have hl4 : Real.log 4 ≤ 2 := by
          have h2 := Real.log_two_lt_d9
          have e : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          linarith
        have : (2 + Real.log 4) / 4 - 1 ≤ 0 := by linarith
        have := Real.exp_le_one_iff.mpr this
        nlinarith
      have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
      linarith
  refine ⟨ρs, ρs * xs, hρs1, by nlinarith, ?_, ?_, ?_⟩
  · intro ρ r hρ hρr
    have := hle ρ r hρ hρr
    show α ρs (ρs * xs) ≤ α ρ r
    rw [hval]; exact this
  · show α ρs (ρs * xs) = _
    rw [hval, hxsdiv]; rfl
  · rw [hxsdiv]; exact hk
