-- Prove2me | solution 1 for MixedPB.theorem_3_one_project_factor_characterization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:41:57.471095+00:00
-- url     : https://prove2.me/submissions/609f3100-97de-4ae9-a994-7ac4cb504eab

import Theorems.hex_f7.hex_83.Thm_MixedPB_theorem_3_equal_split_half_ejr_plus_up_to_one_project
import Theorems.hex_5b.hex_1a.Thm_MixedPB_theorem_3_one_project_fails_above_one_half

set_option autoImplicit false

open MixedPB in
theorem solution (θ : ℝ) :
    (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar),
      EJRPlusK I (αE * θ) 1 Pstar) ↔ θ ≤ 1 / 2 := by
  constructor
  · intro h
    by_contra hθ
    push_neg at hθ
    exact theorem_3_one_project_fails_above_one_half θ hθ h
  · intro hθ n P _ _ I v B_G hBG pre Pstar α αE π b hgreedy hequal hprofile hmin hmes
    have hαE : 0 ≤ αE := by
      obtain ⟨L, ⟨hL1, ⟨j0, hj0⟩⟩, hα⟩ := hmin
      have hb0 : ∀ i, 0 ≤ b i := hprofile.2.2.1.1
      have hπ0 : ∀ i, 0 ≤ π i := hprofile.2.1.1
      have hL0 : 0 ≤ L := by rw [← hj0]; linarith [hb0 j0, hπ0 j0]
      rw [hα]; exact div_nonneg (mul_nonneg hL0 (Nat.cast_nonneg _)) I.budget_pos.le
    have hhalf := theorem_3_equal_split_half_ejr_plus_up_to_one_project I v B_G hBG pre Pstar
      α αE π b hgreedy hequal hprofile hmin hmes
    intro N' hne Q hQ hQc
    obtain ⟨i, hi, hlt⟩ := hhalf N' hne Q hQ hQc
    refine ⟨i, hi, lt_of_le_of_lt ?_ hlt⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast I.n_pos
    have h2 : 0 ≤ (N'.card : ℝ) * I.budget / (n : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) I.budget_pos.le) hnpos.le
    have h1 : αE * θ ≤ αE * (1 / 2) := mul_le_mul_of_nonneg_left hθ hαE
    have := mul_le_mul_of_nonneg_right h1 h2
    calc αE * θ * (N'.card : ℝ) * I.budget / (n : ℝ)
        = αE * θ * ((N'.card : ℝ) * I.budget / (n : ℝ)) := by ring
      _ ≤ αE * (1 / 2) * ((N'.card : ℝ) * I.budget / (n : ℝ)) := this
      _ = _ := by ring
