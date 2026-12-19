-- Prove2me | solution 1 for MixedPB.greedy_cc_representation_can_be_one_over_n_of_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:29:32.558816+00:00
-- url     : https://prove2.me/submissions/bd02effa-5abb-4cc0-887b-c227282c4825

import Theorems.hex_48.hex_c2.Thm_MixedPB_exists_greedy_cc_outcome
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
set_option autoImplicit false
open MixedPB

namespace GreedyCCCoverAux

/-- `k+1` voters, budget `1`. Project `0` costs `1/(2(k+1))` and is approved by voter `0` only;
project `1` costs `1` and is approved by everybody. -/
noncomputable def inst (k : ℕ) : Instance (k + 1) (Fin 2) where
  budget := 1
  approvals := fun i => if i = 0 then Finset.univ else {1}
  cost := ![1 / (2 * ((k : ℝ) + 1)), 1]
  n_pos := Nat.succ_pos k
  budget_pos := by norm_num
  cost_pos := fun p => by fin_cases p <;> simp <;> positivity
  support_nonempty := fun p => ⟨0, by simp⟩

variable {k : ℕ}

lemma supp0 : supporters (inst k) 0 = {0} := by
  ext i; by_cases h : i = 0 <;> simp [supporters, inst, h]
lemma supp1 : supporters (inst k) 1 = Finset.univ := by
  ext i; by_cases h : i = 0 <;> simp [supporters, inst, h]
lemma c0 : (inst k).cost 0 = 1 / (2 * ((k : ℝ) + 1)) := rfl
lemma c1 : (inst k).cost 1 = 1 := rfl
lemma hB : (inst k).budget = 1 := rfl

lemma score0 : greedyCCScore (inst k) ∅ 0 = 2 * ((k : ℝ) + 1) := by
  unfold greedyCCScore
  rw [supp0, c0]
  simp
lemma score1 : greedyCCScore (inst k) ∅ 1 = (k : ℝ) + 1 := by
  unfold greedyCCScore
  rw [supp1, c1]
  simp

lemma c0_pos : 0 < (inst k).cost 0 := (inst k).cost_pos 0
lemma c0_le : (inst k).cost 0 ≤ 1 / 2 := by
  rw [c0]
  have : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

lemma run_unique (T : Finset (Fin 2)) (h : GreedyCCRun (inst k) (inst k).budget ∅ T) : T = {0} := by
  have aff0 : AffordableAt (inst k) (inst k).budget ∅ 0 :=
    ⟨by simp, by simp only [costSet, Finset.sum_empty, zero_add, hB]; linarith [c0_le (k := k)]⟩
  generalize hS : (∅ : Finset (Fin 2)) = S at h
  cases h with
  | stop _ hstop =>
    exfalso; subst hS
    rcases hstop with hex | hall
    · have := hex 0 (by simp)
      simp only [costSet, Finset.sum_empty, zero_add, hB] at this; linarith [c0_le (k := k)]
    · obtain ⟨x, hx⟩ := hall 0
      simp at hx
  | step _ _ p _ haff hmax hrest =>
    subst hS
    have hp0 : p = 0 := by
      by_contra hne
      have hp : p = 1 := by fin_cases p <;> simp_all
      subst hp
      have := hmax 0 aff0
      rw [score0, score1] at this
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    subst hp0
    have e : insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0} := by decide
    rw [e] at hrest
    cases hrest with
    | stop _ _ => rfl
    | step _ _ q _ haffq _ _ =>
      exfalso
      obtain ⟨hqS, hfit⟩ := haffq
      have hq : q = 1 := by fin_cases q <;> simp_all
      subst hq
      simp only [costSet, Finset.sum_singleton, c1, hB] at hfit
      linarith [c0_pos (k := k)]

end GreedyCCCoverAux

open GreedyCCCoverAux in
theorem solution (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsGreedyCCOutcome I I.budget ∅ Q) ∧
      (∀ Q, IsGreedyCCOutcome I I.budget ∅ Q → (representedVoters I Q).card = 1) ∧
      ∃ S : Finset (Fin m), costSet I S ≤ I.budget ∧ representedVoters I S = Finset.univ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨2, inst k, exists_greedy_cc_outcome _ _ _, ?_, {1}, ?_, ?_⟩
  · intro Q hQ
    have := run_unique Q hQ
    subst this
    have : representedVoters (inst k) {0} = {0} := by
      ext i
      by_cases h : i = 0 <;> simp [representedVoters, inst, h]
    rw [this, Finset.card_singleton]
  · simp [costSet, c1, hB]
  · ext i
    by_cases h : i = 0 <;> simp [representedVoters, inst, h]
