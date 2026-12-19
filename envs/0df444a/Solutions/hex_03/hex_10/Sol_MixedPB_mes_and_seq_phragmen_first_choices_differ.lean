-- Prove2me | solution 1 for MixedPB.mes_and_seq_phragmen_first_choices_differ
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:06:57.977013+00:00
-- url     : https://prove2.me/submissions/40fe99a9-ad33-408d-8f53-da2094f02d6e

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen

set_option autoImplicit false

namespace MixedPB
namespace MESvsPhrag

/-- Project 0 (cost 1) approved by all three voters; project 1 (cost 1/10) by voter 0. -/
noncomputable def inst : Instance 3 (Fin 2) where
  budget := 3
  approvals := ![{0, 1}, {0}, {0}]
  cost := ![1, 1 / 10]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma sup0 : supporters inst 0 = Finset.univ := by simp only [supporters, inst]; decide
lemma sup1 : supporters inst 1 = {0} := by simp only [supporters, inst]; decide
lemma c0 : inst.cost 0 = 1 := rfl
lemma c1 : inst.cost 1 = 1 / 10 := rfl

noncomputable def start : MESState 3 (Fin 2) := ⟨∅, fun _ => 1⟩

lemma rate0_ge (σ : ℝ) (h : MESRate inst inst.cost start 0 σ) : 1 / 3 ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [sup0, c0] at hsum
  simp [start, Finset.sum_const] at hsum
  have := min_le_right 1 σ
  linarith

lemma least0 : IsLeastMESRate inst inst.cost start 0 (1 / 3) := by
  refine ⟨⟨by norm_num, ?_⟩, fun σ h => rate0_ge σ h⟩
  rw [sup0, c0]; simp [start, Finset.sum_const]; norm_num

lemma rate1_ge (σ : ℝ) (h : MESRate inst inst.cost start 1 σ) : 1 ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [sup1, c1] at hsum
  simp [start] at hsum
  by_contra hlt; push Not at hlt
  have : min 1 (σ * (1 / 10)) < 1 / 10 := by
    apply lt_of_le_of_lt (min_le_right _ _); nlinarith
  linarith

lemma purch0 : MESPurchasable inst start 0 := by
  refine ⟨by simp [start], ?_⟩
  simp [SupporterFunds, sup0, c0, start, Finset.sum_const]

end MESvsPhrag
end MixedPB

open MixedPB MixedPB.MESvsPhrag in
theorem solution :
    ∃ (I : Instance 3 (Fin 2)) (a b : Fin 2), a ≠ b ∧
      -- MES from equal budgets B/n selects only `a`
      (∃ ρ, MESSelects I I.cost ⟨∅, fun _ => I.budget / 3⟩ a ρ) ∧
      (∀ r ρ, MESSelects I I.cost ⟨∅, fun _ => I.budget / 3⟩ r ρ → r = a) ∧
      -- Seq-Phragmén from zero loads selects only `b`
      (∀ p t, phragmenEarned I (fun _ => 0) p t = I.cost p →
        (∀ q, AffordableAt I I.budget ∅ q → ∀ s < t,
          phragmenEarned I (fun _ => 0) q s < I.cost q) → p = b) := by
  have hst : (⟨∅, fun _ => inst.budget / 3⟩ : MESState 3 (Fin 2)) = start := by
    simp [start, inst]
  refine ⟨inst, 0, 1, by decide, ?_, ?_, ?_⟩
  · rw [hst]
    refine ⟨1 / 3, purch0, least0, fun q σ _ hl => ?_⟩
    fin_cases q
    · exact rate0_ge σ hl.1
    · have := rate1_ge σ hl.1; linarith
  · rw [hst]
    intro r ρ hsel
    by_contra hne
    have hr : r = 1 := by fin_cases r <;> simp_all
    subst hr
    have h1 := rate1_ge ρ hsel.2.1.1
    have h2 := hsel.2.2 0 (1 / 3) purch0 least0
    linarith
  · intro p t ht hmin
    by_contra hne
    have hp : p = 0 := by fin_cases p <;> simp_all
    subst hp
    have haff : AffordableAt inst inst.budget ∅ 1 := by
      refine ⟨by simp, ?_⟩; simp [costSet, inst]; norm_num
    -- earnings of project 0 at time t equal 3·max 0 t = 1, so t = 1/3
    have ht' : 3 * max 0 t = 1 := by
      unfold phragmenEarned at ht; rw [sup0, c0] at ht
      simp [Finset.sum_const] at ht; linarith
    have htv : t = 1 / 3 := by
      rcases le_total 0 t with h | h
      · rw [max_eq_right h] at ht'; linarith
      · rw [max_eq_left h] at ht'; linarith
    have := hmin 1 haff (1 / 10) (by rw [htv]; norm_num)
    unfold phragmenEarned at this; rw [sup1, c1] at this
    simp at this
