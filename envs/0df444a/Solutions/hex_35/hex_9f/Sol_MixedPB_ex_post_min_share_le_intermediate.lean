-- Prove2me | solution 1 for MixedPB.ex_post_min_share_le_intermediate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:01:35.487916+00:00
-- url     : https://prove2.me/submissions/938b6f9f-a14d-43a1-966e-c3cea1e87ba8

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (α β : ℝ) (x : ℕ) (hβ : 0 ≤ β)
    (π b bx b' : Fin n → ℝ) (s s' : ℝ)
    (hpost : IsExPostIncrease I P₀ α β x π b bx)
    (hint : IsIntermediateIncrease I P₀ α β x π b')
    (hs : IsMinimumVoterBudgetShare I π bx s)
    (hs' : IsMinimumVoterBudgetShare I π b' s') :
    s ≤ s' := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  obtain ⟨⟨-, -, ⟨hb0, hbsum⟩, -⟩, rfl⟩ := hpost
  obtain ⟨-, -, L', hL', hL'max⟩ := hint
  obtain ⟨M, hM, rfl⟩ := hs
  obtain ⟨M', hM', rfl⟩ := hs'
  have hM'L' : M' = L' := by
    obtain ⟨h1, k, hk⟩ := hM'; obtain ⟨h2, k', hk'⟩ := hL'
    have := h1 k'; have := h2 k; linarith
  subst hM'L'
  have hinc : 0 ≤ (x : ℝ) * β / n := div_nonneg (mul_nonneg (Nat.cast_nonneg x) hβ) hn.le
  have hprof : BudgetProfile I (IncreasedShare I α β x) (fun i => b i + (x : ℝ) * β / n) := by
    refine ⟨fun i => add_nonneg (hb0 i) hinc, ?_⟩
    rw [Finset.sum_add_distrib, hbsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      IncreasedShare]
    field_simp
  have hle : M ≤ M' := hL'max _ M hprof hM
  have : M * n ≤ M' * n := mul_le_mul_of_nonneg_right hle hn.le
  exact div_le_div_of_nonneg_right this hB.le
