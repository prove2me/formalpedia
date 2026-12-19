-- Prove2me | solution 1 for MixedPB.rebalanced_budgets_monotone_in_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:53:25.639202+00:00
-- url     : https://prove2.me/submissions/c125e4a2-f207-4837-84bb-f693b735d978

import Theorems.hex_bc.hex_81.Thm_MixedPB_rebalanced_profile_is_water_filling

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α α' : ℝ) (hα : 0 ≤ α) (hαα' : α ≤ α') (π b b' : Fin n → ℝ)
    (hb : IsRebalanced I α π b) (hb' : IsRebalanced I α' π b') :
    ∀ i, b i ≤ b' i := by
  have hα' : 0 ≤ α' := le_trans hα hαα'
  have hsum := hb.1.2
  have hsum' := hb'.1.2
  obtain ⟨L, hL, -⟩ := rebalanced_profile_is_water_filling I α hα π b hb
  obtain ⟨L', hL', ⟨-, k, hk⟩⟩ := rebalanced_profile_is_water_filling I α' hα' π b' hb'
  have hLL : L ≤ L' := by
    by_contra hlt
    push Not at hlt
    have hk0 : 0 ≤ b' k := hb'.1.1 k
    have hπk : π k ≤ L' := by linarith
    have hge : ∀ i, b' i ≤ b i := fun i => by
      rw [hL i, hL' i]; exact max_le_max le_rfl (by linarith)
    have hstrict : b' k < b k := by
      rw [hL k, hL' k, max_eq_right (by linarith : (0:ℝ) ≤ L' - π k)]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have : ∑ i, b' i < ∑ i, b i :=
      Finset.sum_lt_sum (fun i _ => hge i) ⟨k, Finset.mem_univ k, hstrict⟩
    have hB := I.budget_pos
    nlinarith
  intro i
  rw [hL i, hL' i]; exact max_le_max le_rfl (by linarith)
