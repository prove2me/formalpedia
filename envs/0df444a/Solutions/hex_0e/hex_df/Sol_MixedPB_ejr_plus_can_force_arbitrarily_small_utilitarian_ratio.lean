-- Prove2me | solution 1 for MixedPB.ejr_plus_can_force_arbitrarily_small_utilitarian_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:07:05.667673+00:00
-- url     : https://prove2.me/submissions/30ede91b-44e2-46d7-aa9a-4e1c0bbcfe91

import Theorems.hex_10.hex_fb.Thm_MixedPB_ejr_plus_represents_voters_with_project_within_share

set_option autoImplicit false

namespace MixedPB
namespace PriceEJR

/-- Voter 0 approves project 0 (cost 1) and project 1 (cost `δ`); voter 1 approves project 2
(cost `δ`); budget 1. -/
noncomputable def inst (δ : ℝ) (hδ : 0 < δ) : Instance 2 (Fin 3) where
  budget := 1
  approvals := ![{0, 1}, {2}]
  cost := ![1, δ, δ]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp [hδ]
  support_nonempty := by intro p; fin_cases p <;> decide

variable (δ : ℝ) (hδ : 0 < δ)

lemma cs (S : Finset (Fin 3)) : costSet (inst δ hδ) S =
    (if (0 : Fin 3) ∈ S then 1 else 0) + (if (1 : Fin 3) ∈ S then δ else 0) +
      (if (2 : Fin 3) ∈ S then δ else 0) := by
  unfold costSet
  have h : S = Finset.univ.filter (· ∈ S) := by ext; simp
  conv_lhs => rw [h]
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [inst]

lemma welfare_eq (S : Finset (Fin 3)) : welfare (inst δ hδ) S =
    costSet (inst δ hδ) (S ∩ {0, 1}) + costSet (inst δ hδ) (S ∩ {2}) := by
  unfold welfare costSatisfaction
  rw [Fin.sum_univ_two]
  rfl

lemma csat_nonneg (i : Fin 2) (S : Finset (Fin 3)) : 0 ≤ costSatisfaction (inst δ hδ) i S := by
  unfold costSatisfaction costSet
  exact Finset.sum_nonneg fun p _ => ((inst δ hδ).cost_pos p).le

lemma ejr_S0 : EJRPlus (inst δ hδ) 1 {1, 2} := by
  intro N' hN' p hp
  simp only [Finset.mem_sdiff, commonApproved, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hcommon, hpS⟩ := hp
  have hp0 : p = 0 := by
    have : p ≠ 1 ∧ p ≠ 2 := by simp_all
    fin_cases p <;> simp_all
  subst hp0
  -- only voter 0 approves project 0
  have hsub : N' ⊆ {0} := by
    intro i hi
    have := hcommon i hi
    fin_cases i
    · simp
    · simp [inst] at this
  obtain ⟨i, hi⟩ := hN'
  have hi0 : i = 0 := by simpa using hsub hi
  subst hi0
  refine ⟨0, hi, ?_⟩
  have hcard : (N'.card : ℝ) ≤ 1 := by
    have := Finset.card_le_card hsub; simp at this; exact_mod_cast this
  have hc0 : (inst δ hδ).cost 0 = 1 := rfl
  have hb : (inst δ hδ).budget = 1 := rfl
  rw [hc0, hb]
  have := csat_nonneg δ hδ 0 {1, 2}
  have h2 : (1 : ℝ) * N'.card * 1 / ((2 : ℕ) : ℝ) ≤ 1 / 2 := by
    push_cast; linarith
  linarith

end PriceEJR
end MixedPB

open MixedPB MixedPB.PriceEJR in
theorem solution :
    ∀ ε : ℝ, 0 < ε → ∃ (I : Instance 2 (Fin 3)) (S₀ Sopt : Finset (Fin 3)),
      FeasibleAt I I.budget S₀ ∧ EJRPlus I 1 S₀ ∧
      FeasibleAt I I.budget Sopt ∧ 0 < welfare I Sopt ∧
      ∀ S, FeasibleAt I I.budget S → EJRPlus I 1 S →
        welfare I S ≤ ε * welfare I Sopt := by
  intro ε hε
  set δ := min (ε / 2) (1 / 4) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  have hδ2 : δ ≤ ε / 2 := min_le_left _ _
  have hw0 : welfare (inst δ hδ) {0} = 1 := by
    rw [welfare_eq, cs, cs]; simp
  refine ⟨inst δ hδ, {1, 2}, {0}, ?_, ejr_S0 δ hδ, ?_, ?_, ?_⟩
  · show costSet _ _ ≤ 1
    rw [cs]; simp; linarith
  · show costSet _ _ ≤ 1
    rw [cs]; simp
  · rw [hw0]; norm_num
  · intro S hS hejr
    rw [hw0, mul_one]
    have hrep := (ejr_plus_represents_voters_with_project_within_share (inst δ hδ) 1 S hejr).1
    have hshare : δ ≤ 1 * (inst δ hδ).budget / ((2 : ℕ) : ℝ) := by
      have hb : (inst δ hδ).budget = 1 := rfl
      rw [hb]; push_cast; linarith
    have h2 : (2 : Fin 3) ∈ S := by
      obtain ⟨x, hx⟩ := hrep 1 2 (by simp [inst]) hshare
      rw [Finset.mem_inter] at hx
      have hx2 : x = 2 := by simpa [inst] using hx.1
      rw [← hx2]; exact hx.2
    have h0 : (0 : Fin 3) ∉ S := by
      intro h0
      have := hS
      unfold FeasibleAt at this
      rw [cs] at this
      simp [h0, h2] at this
      have hb : (inst δ hδ).budget = 1 := rfl
      rw [hb] at this
      split_ifs at this <;> linarith
    rw [welfare_eq, cs, cs]
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    simp [h0]
    split_ifs <;> linarith
