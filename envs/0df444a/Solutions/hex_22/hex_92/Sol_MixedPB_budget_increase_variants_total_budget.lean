-- Prove2me | solution 1 for MixedPB.budget_increase_variants_total_budget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:50:53.184065+00:00
-- url     : https://prove2.me/submissions/efb8797f-c19f-4c3a-af0e-465bae0623b3

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (α β : ℝ) (hβ : 0 ≤ β) (x : ℕ) :
    (∀ π b, IsExAnteIncrease I P₀ α β x π b →
      (∀ i, 0 ≤ b i) ∧ ∑ i, b i = α * I.budget + x * β) ∧
    (∀ π b, IsIntermediateIncrease I P₀ α β x π b →
      (∀ i, 0 ≤ b i) ∧ ∑ i, b i = α * I.budget + x * β) ∧
    (∀ π b bx, IsExPostIncrease I P₀ α β x π b bx →
      (∀ i, 0 ≤ bx i) ∧ ∑ i, bx i = α * I.budget + x * β) := by
  have hB : I.budget ≠ 0 := ne_of_gt I.budget_pos
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp I.n_pos)
  have hshare : IncreasedShare I α β x * I.budget = α * I.budget + x * β := by
    unfold IncreasedShare; field_simp
  refine ⟨fun π b h => ?_, fun π b h => ?_, fun π b bx h => ?_⟩
  · obtain ⟨_, _, ⟨hnn, hsum⟩, _⟩ := h
    exact ⟨hnn, hsum.trans hshare⟩
  · obtain ⟨_, ⟨hnn, hsum⟩, _⟩ := h
    exact ⟨hnn, hsum.trans hshare⟩
  · obtain ⟨⟨_, _, ⟨hnn, hsum⟩, _⟩, rfl⟩ := h
    refine ⟨fun i => add_nonneg (hnn i) (by positivity), ?_⟩
    rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
