-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_fAlpha_half_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:40:30.196966+00:00
-- url     : https://prove2.me/submissions/4afcdf2d-e841-49ce-a03c-84824d130f66

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg

lemma fAlpha_half_eq_of_sq (x₁ x₂ c₁ c₂ : ℝ) (h₁ : 0 < x₁) (h₁' : x₁ < 1) (h₂ : 0 < x₂) (h₂' : x₂ < 1)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (e₁ : (1 - x₁) / x₁ = c₁ ^ 2) (e₂ : (1 - x₂) / x₂ = c₂ ^ 2) :
    fAlpha (1 / 2) x₁ x₂ = 1 / (1 + c₁ * c₂) := by
  unfold fAlpha
  rw [if_neg (by intro h; rcases h with h | h <;> linarith [h.1, h.2]),
    if_neg (by intro h; rcases h with h | h <;> linarith),
    if_neg (by intro h; rcases h with h | h <;> linarith), e₁, e₂,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq hc₁, Real.sqrt_sq hc₂]

theorem binRegret_fAlpha_half_ge :
    (0.0295 : ℝ) ≤ binRegret (fAlpha (1 / 2)) (144 / 1105) 1 (19 / 50) (1343680 / 4748983) 1
      (1343680 / 4748983) 1 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]
  have hH := fAlpha_half_eq_of_sq (169 / 233) (169 / 233) (8 / 13) (8 / 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hHL := fAlpha_half_eq_of_sq (169 / 233) (144 / 1105) (8 / 13) (31 / 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLH := fAlpha_half_eq_of_sq (144 / 1105) (169 / 233) (31 / 12) (8 / 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL := fAlpha_half_eq_of_sq (144 / 1105) (144 / 1105) (31 / 12) (31 / 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hH, hHL, hLH, hL]
  norm_num

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (0.0295 : ℝ) ≤ binRegret (fAlpha (1 / 2)) (144 / 1105) 1 (19 / 50) (1343680 / 4748983) 1
      (1343680 / 4748983) 1 :=
  binRegret_fAlpha_half_ge
