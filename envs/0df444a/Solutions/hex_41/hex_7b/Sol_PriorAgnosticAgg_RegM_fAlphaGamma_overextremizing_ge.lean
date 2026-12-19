-- Prove2me | solution 1 for PriorAgnosticAgg.RegM_fAlphaGamma_overextremizing_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:38:07.955921+00:00
-- url     : https://prove2.me/submissions/5e114674-7c5e-4ee7-94bb-5f2ac2ba9b8d

import Mathlib
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Theorems.hex_98.hex_6b.Thm_PriorAgnosticAgg_binRegret_le_RegM_mean

universe u

namespace PriorAgnosticAgg

lemma fA_gen (α γ x y r : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hr : (1 - x) / x * ((1 - y) / y) = r) : fAlphaGamma α γ (1/2) x y = 1 / (1 + r ^ α) := by
  unfold fAlphaGamma
  rw [if_neg (by norm_num), if_neg (by norm_num),
    if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith), if_neg (by rintro (h | h) <;> linarith),
    if_neg (by rintro (h | h) <;> linarith)]
  rw [show (1/2:ℝ) / (1 - 1/2) = 1 by norm_num, Real.one_rpow, one_mul,
    ← Real.mul_rpow (div_nonneg (by linarith) hx0.le) (div_nonneg (by linarith) hy0.le), hr]

lemma lb_below {x hi t : ℝ} (h : x ≤ hi) (hc : hi ≤ t) : (t - hi) ^ 2 ≤ (x - t) ^ 2 := by nlinarith
lemma lb_above {x lo t : ℝ} (h : lo ≤ x) (hc : t ≤ lo) : (lo - t) ^ 2 ≤ (x - t) ^ 2 := by nlinarith

theorem binRegret_fAlphaGamma_overextremizing_ge (α γ : ℝ) (hα : 1 ≤ α) :
    (357/10000:ℝ) ≤ binRegret (fAlphaGamma α γ ((1 - (99/149:ℝ)) * (1/200) + (99/149:ℝ) * (3/4)))
      (1/200) (3/4) (99/149) 0 (23/25) 0 (23/25) := by
  have hμ : (1 - (99/149:ℝ)) * (1/200) + (99/149:ℝ) * (3/4) = 1/2 := by norm_num
  rw [hμ]
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]
  rw [fA_gen α γ (3/4) (3/4) (1/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fA_gen α γ (3/4) (619/5792) (5173/1857) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fA_gen α γ (619/5792) (3/4) (5173/1857) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fA_gen α γ (619/5792) (619/5792) (26759929/383161) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have p1 : (1/9:ℝ) ^ α ≤ 1/9 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (x := (1/9:ℝ)) (by norm_num) (by norm_num) hα
  have q1 : 0 ≤ (1/9:ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
  have p2 : (5173/1857:ℝ) ≤ (5173/1857:ℝ) ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (5173/1857:ℝ)) (by norm_num) hα
  have p3 : (26759929/383161:ℝ) ≤ (26759929/383161:ℝ) ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (26759929/383161:ℝ)) (by norm_num) hα
  have f1 : 9/10 ≤ 1 / (1 + (1/9:ℝ) ^ α) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have f2 : 1 / (1 + (5173/1857:ℝ) ^ α) ≤ 1857/7030 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have f3 : 1 / (1 + (26759929/383161:ℝ) ^ α) ≤ 383161/27143090 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have e1 := lb_above f1 (by norm_num : (3/4:ℝ) ≤ 9/10)
  have e2 := lb_below f2 (by norm_num : (1857/7030:ℝ) ≤ 3/4)
  have e3 := lb_below f3 (by norm_num : (383161/27143090:ℝ) ≤ 1813/126584)
  have num : (357/10000:ℝ) ≤ 52371/93125 * (9/10 - 3/4) ^ 2 + 2 * (4554/93125 * (3/4 - 1857/7030) ^ 2)
      + 31646/93125 * (1813/126584 - 383161/27143090) ^ 2 := by norm_num
  nlinarith

theorem RegM_fAlphaGamma_overextremizing_ge :
    (((357/10000 : ℝ)) : EReal) ≤
      ⨅ α ∈ Set.Ici (1:ℝ), ⨅ γ : ℝ, RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI := by
  refine le_iInf₂ fun α hα => le_iInf fun γ => ?_
  have h := binRegret_le_RegM_mean.{u} (fun μ => fAlphaGamma α γ μ) (1/200) (3/4) ⟨by norm_num, by norm_num, by norm_num⟩ (99/149) 0 (23/25) 0 (23/25)
    ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
  refine le_trans (EReal.coe_le_coe_iff.mpr (binRegret_fAlphaGamma_overextremizing_ge α γ hα)) (le_trans h ?_)
  unfold RegM
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI) =>
    ((regretM (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) J : ℝ) : EReal)) I hI.1

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (((357/10000 : ℝ)) : EReal) ≤
      ⨅ α ∈ Set.Ici (1:ℝ), ⨅ γ : ℝ, RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI :=
  PriorAgnosticAgg.RegM_fAlphaGamma_overextremizing_ge
