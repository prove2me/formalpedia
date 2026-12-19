-- Prove2me | solution 1 for MixedPB.theorem_3_equal_split_ejr_plus_two_projects_factor_18_25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:35:23.211263+00:00
-- url     : https://prove2.me/submissions/091f5098-0832-4fcd-a1d1-7a0764bb69f7

import Theorems.hex_5f.hex_a0.Thm_MixedPB_theorem_3_equal_split_ejr_plus_k_rate_chain_condition

set_option autoImplicit false

namespace MixedPB.T3Chain2

theorem one_sub_frac (a u : ℝ) (ha : a ≠ 0) : 1 - u / a = (a - u) / a := by
  field_simp

theorem one_sub_frac_pow (a u : ℝ) (ha : a ≠ 0) (m : ℕ) :
    1 - ((a - u) / a) ^ m = (a ^ m - (a - u) ^ m) / a ^ m := by
  rw [div_pow]; field_simp

end MixedPB.T3Chain2

open MixedPB MixedPB.T3Chain2 in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    EJRPlusK I (αE * (18 / 25)) 2 Pstar := by
  refine theorem_3_equal_split_ejr_plus_k_rate_chain_condition I v B_G hBG pre Pstar α αE π b
    hgreedy hequal hprofile hmin hmes 2 (by norm_num) (18 / 25) (by norm_num) ?_
  intro u hu hku
  push_cast at hku ⊢
  have ha : (18 / 25 : ℝ) - (2 - 1) * u = 18 / 25 - u := by ring
  rw [ha]
  generalize hadef : (18 / 25 : ℝ) - u = a
  have ha0 : 0 < a := by rw [← hadef]; linarith
  have hu' : u = 18 / 25 - a := by rw [← hadef]; ring
  rw [one_sub_frac a u ha0.ne']
  by_cases h1 : 11 / 50 ≤ u
  · refine ⟨1, le_rfl, ?_, ?_⟩
    · simp; linarith
    · rw [one_sub_frac_pow a u ha0.ne' 1]
      push_cast
      rw [pow_one, pow_one, le_div_iff₀ ha0]; nlinarith
  push_neg at h1
  by_cases h2 : 13 / 100 ≤ u
  · refine ⟨2, by norm_num, ?_, ?_⟩
    · norm_num
      rw [le_div_iff₀ ha0]; nlinarith
    · rw [one_sub_frac_pow a u ha0.ne' 2]
      push_cast
      rw [le_div_iff₀ (by positivity)]
      subst hu'
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1.le)]
  push_neg at h2
  refine ⟨3, by norm_num, ?_, ?_⟩
  · norm_num
    rw [div_pow, le_div_iff₀ (by positivity)]
    subst hu'
    nlinarith [mul_pos hu hu, mul_pos (mul_pos hu hu) hu, mul_pos hu (sub_pos.2 h2)]
  · rw [one_sub_frac_pow a u ha0.ne' 3]
    push_cast
    rw [le_div_iff₀ (by positivity)]
    subst hu'
    nlinarith [mul_pos hu hu, mul_pos (mul_pos hu hu) hu, mul_pos hu (sub_pos.2 h2)]
