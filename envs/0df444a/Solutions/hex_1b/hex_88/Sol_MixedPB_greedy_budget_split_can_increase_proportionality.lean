-- Prove2me | solution 1 for MixedPB.greedy_budget_split_can_increase_proportionality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:08:34.044275+00:00
-- url     : https://prove2.me/submissions/91ea76e5-e188-4fa1-9f94-e580bb6e1e67

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace GSP

noncomputable def inst : Instance 3 (Fin 2) where
  budget := 9
  approvals := fun i => if i = 2 then {1} else {0}
  cost := ![7, 3]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun p => by fin_cases p <;> norm_num
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

lemma supp0 : supporters inst 0 = {0, 1} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [inst]
lemma supp1 : supporters inst 1 = {2} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [inst]
lemma c0 : inst.cost 0 = 7 := rfl
lemma c1 : inst.cost 1 = 3 := rfl
lemma hB : inst.budget = 9 := rfl
lemma fin2 (q : Fin 2) : q = 0 ∨ q = 1 := by fin_cases q <;> simp
lemma cset_empty : costSet inst ∅ = 0 := by simp [costSet]
lemma cset0 : costSet inst {0} = 7 := by unfold costSet; rw [Finset.sum_singleton, c0]
lemma cset1 : costSet inst {1} = 3 := by unfold costSet; rw [Finset.sum_singleton, c1]

/-- Every standard Greedy run at budget `B'` from `{q}` where nothing else fits stops there. -/
lemma stop_only (B' : ℝ) (S T : Finset (Fin 2)) (h : GreedyRun inst B' .standard S T)
    (hno : ∀ q, ¬ AffordableAt inst B' S q) : T = S := by
  cases h with
  | stop _ _ => rfl
  | stop_early _ _ hv _ _ => cases hv
  | step_early _ _ _ hv _ _ _ => cases hv
  | step_standard _ _ q _ hmax _ => exact absurd hmax.1 (hno q)

lemma full_greedy (T : Finset (Fin 2)) (h : GreedyRun inst 9 .standard ∅ T) : T = {0} := by
  generalize hS : (∅ : Finset (Fin 2)) = S at h
  cases h with
  | stop _ hstop =>
    subst hS; have := hstop 0 (by simp); rw [cset_empty, c0] at this; norm_num at this
  | stop_early _ _ hv _ _ => cases hv
  | step_early _ _ _ hv _ _ _ => cases hv
  | step_standard _ _ p _ hmax hrest =>
    subst hS
    have hp : p = 0 := by
      rcases fin2 p with rfl | rfl
      · rfl
      · have := hmax.2 0 ⟨by simp, by rw [cset_empty, c0]; norm_num⟩
        rw [supp0, supp1] at this; simp at this
    subst hp
    simp only [insert_empty_eq] at hrest
    refine stop_only 9 _ _ hrest fun q ⟨hq, hle⟩ => ?_
    rcases fin2 q with rfl | rfl
    · simp at hq
    · rw [cset0, c1] at hle; norm_num at hle

lemma split_greedy (T Q : Finset (Fin 2)) (hT : GreedyRun inst (9 / 2) .standard ∅ T)
    (hQ : GreedyRun inst 9 .standard T Q) : Q = {1} := by
  have hT1 : T = {1} := by
    generalize hS : (∅ : Finset (Fin 2)) = S at hT
    cases hT with
    | stop _ hstop =>
      subst hS; have := hstop 1 (by simp); rw [cset_empty, c1] at this; norm_num at this
    | stop_early _ _ hv _ _ => cases hv
    | step_early _ _ _ hv _ _ _ => cases hv
    | step_standard _ _ p _ hmax hrest =>
      subst hS
      have hp : p = 1 := by
        rcases fin2 p with rfl | rfl
        · have := hmax.1.2; rw [cset_empty, c0] at this; norm_num at this
        · rfl
      subst hp
      simp only [insert_empty_eq] at hrest
      refine stop_only (9 / 2) _ _ hrest fun q ⟨hq, hle⟩ => ?_
      rcases fin2 q with rfl | rfl
      · rw [cset1, c0] at hle; norm_num at hle
      · simp at hq
  subst hT1
  refine stop_only 9 _ _ hQ fun q ⟨hq, hle⟩ => ?_
  rcases fin2 q with rfl | rfl
  · rw [cset1, c0] at hle; norm_num at hle
  · simp at hq

end GSP

open GSP in
theorem solution : ∃ (I : Instance 3 (Fin 2)), I.budget = 9 ∧
    (∃ Q, IsGreedyOutcome I .standard I.budget ∅ Q) ∧
    (∀ Q, IsGreedyOutcome I .standard I.budget ∅ Q → ¬ EJRPlus I 1 Q) ∧
    (∃ T Q, IsGreedyOutcome I .standard (I.budget / 2) ∅ T ∧
      IsGreedyOutcome I .standard I.budget T Q) ∧
    (∀ T Q, IsGreedyOutcome I .standard (I.budget / 2) ∅ T →
      IsGreedyOutcome I .standard I.budget T Q → EJRPlus I 1 Q) := by
  have hb2 : inst.budget / 2 = 9 / 2 := by rw [hB]
  have hex0 : ExhaustiveAt inst 9 {0} := by
    intro q hq; rcases fin2 q with rfl | rfl
    · simp at hq
    · rw [cset0, c1]; norm_num
  have hex1a : ExhaustiveAt inst (9 / 2) {1} := by
    intro q hq; rcases fin2 q with rfl | rfl
    · rw [cset1, c0]; norm_num
    · simp at hq
  have hex1b : ExhaustiveAt inst 9 {1} := by
    intro q hq; rcases fin2 q with rfl | rfl
    · rw [cset1, c0]; norm_num
    · simp at hq
  refine ⟨inst, rfl, ⟨{0}, ?_⟩, ?_, ⟨{1}, {1}, ?_, ?_⟩, ?_⟩
  · refine GreedyRun.step_standard ∅ {0} 0 rfl
      ⟨⟨by simp, by rw [cset_empty, c0, hB]; norm_num⟩, fun q _ => ?_⟩
      (by simpa [hB] using GreedyRun.stop _ hex0)
    rcases fin2 q with rfl | rfl
    · exact le_rfl
    · rw [supp0, supp1]; simp
  · intro Q hQ hejr
    rw [hB] at hQ
    have := full_greedy Q hQ
    subst this
    have hmem : (1 : Fin 2) ∈ commonApproved inst {2} \ {0} := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, by decide⟩
      rw [Finset.mem_singleton] at hi; subst hi; simp [inst]
    obtain ⟨i, hi, hlt⟩ := hejr {2} (Finset.singleton_nonempty _) 1 hmem
    rw [Finset.mem_singleton] at hi; subst hi
    have hs : costSatisfaction inst 2 {0} = 0 := by
      unfold costSatisfaction costSet
      have : ({0} : Finset (Fin 2)) ∩ inst.approvals 2 = ∅ := by
        ext q; fin_cases q <;> simp [inst]
      rw [this, Finset.sum_empty]
    rw [hs, c1, hB] at hlt; norm_num at hlt
  · rw [hb2]
    refine GreedyRun.step_standard ∅ {1} 1 rfl
      ⟨⟨by simp, by rw [cset_empty, c1]; norm_num⟩, fun q hq => ?_⟩
      (by simpa using GreedyRun.stop _ hex1a)
    rcases fin2 q with rfl | rfl
    · have := hq.2; rw [cset_empty, c0] at this; norm_num at this
    · exact le_rfl
  · rw [hB]; exact GreedyRun.stop _ hex1b
  · intro T Q hT hQ
    rw [hb2] at hT; rw [hB] at hQ
    have := split_greedy T Q hT hQ
    subst this
    intro N' hne p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hpc, hpn⟩ := hp
    have hp0 : p = 0 := by
      rcases fin2 p with rfl | rfl
      · rfl
      · simp at hpn
    subst hp0
    have hall := (Finset.mem_filter.mp hpc).2
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, hi, ?_⟩
    have hsub : N' ⊆ {0, 1} := by
      intro j hj
      have := hall j hj
      fin_cases j <;> simp_all [inst]
    have hcard : (N'.card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hs : 0 ≤ costSatisfaction inst i {1} := by
      unfold costSatisfaction costSet
      exact Finset.sum_nonneg fun q _ => (inst.cost_pos q).le
    rw [hB, c0]
    push_cast
    nlinarith
