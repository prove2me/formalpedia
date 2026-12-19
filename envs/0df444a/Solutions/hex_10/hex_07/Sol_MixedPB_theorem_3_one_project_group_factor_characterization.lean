-- Prove2me | solution 1 for MixedPB.theorem_3_one_project_group_factor_characterization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:42:55.219425+00:00
-- url     : https://prove2.me/submissions/516b3199-cf5c-471a-a786-286cbe819e28

import Theorems.hex_aa.hex_16.Thm_MixedPB_theorem_3_one_project_exact_group_factor
import Theorems.hex_6f.hex_40.Thm_MixedPB_theorem_3_one_project_group_size_upper_bound

set_option autoImplicit false

open MixedPB in
theorem solution (g : ℕ) (hg : 1 ≤ g) (θ : ℝ) :
    (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar)
      (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ g)
      (q : P) (hq : q ∈ commonApproved I N' \ Pstar),
      ∃ i ∈ N', αE * θ * (N'.card : ℝ) * I.budget / (n : ℝ) <
        costSatisfaction I i Pstar + I.cost q) ↔ θ ≤ ((g : ℝ) + 1) / (2 * g) := by
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  constructor
  · intro h
    by_contra hθ
    push_neg at hθ
    exact theorem_3_one_project_group_size_upper_bound g hg θ hθ h
  · intro hθ n P _ _ I v B_G hBG pre Pstar α αE π b hgreedy hequal hprofile hmin hmes N' hne
      hcard q hq
    have hαE : 0 ≤ αE := by
      obtain ⟨L, ⟨hL1, ⟨j0, hj0⟩⟩, hα⟩ := hmin
      have hb0 : ∀ i, 0 ≤ b i := hprofile.2.2.1.1
      have hπ0 : ∀ i, 0 ≤ π i := hprofile.2.1.1
      have hL0 : 0 ≤ L := by rw [← hj0]; linarith [hb0 j0, hπ0 j0]
      rw [hα]; exact div_nonneg (mul_nonneg hL0 (Nat.cast_nonneg _)) I.budget_pos.le
    obtain ⟨i, hi, hlt⟩ := theorem_3_one_project_exact_group_factor I v B_G hBG pre Pstar α αE
      π b hgreedy hequal hprofile hmin hmes N' hne q hq
    refine ⟨i, hi, lt_of_le_of_lt ?_ hlt⟩
    have hc : (1 : ℝ) ≤ N'.card := by exact_mod_cast Finset.card_pos.2 hne
    have hcg : (N'.card : ℝ) ≤ g := by exact_mod_cast hcard
    have hfac : θ ≤ ((N'.card : ℝ) + 1) / (2 * (N'.card : ℝ)) := by
      refine hθ.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hnpos : (0 : ℝ) < n := by exact_mod_cast I.n_pos
    have h2 : 0 ≤ (N'.card : ℝ) * I.budget / (n : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) I.budget_pos.le) hnpos.le
    have h1 := mul_le_mul_of_nonneg_left hfac hαE
    have := mul_le_mul_of_nonneg_right h1 h2
    calc αE * θ * (N'.card : ℝ) * I.budget / (n : ℝ)
        = αE * θ * ((N'.card : ℝ) * I.budget / (n : ℝ)) := by ring
      _ ≤ αE * (((N'.card : ℝ) + 1) / (2 * (N'.card : ℝ))) *
          ((N'.card : ℝ) * I.budget / (n : ℝ)) := this
      _ = _ := by ring
