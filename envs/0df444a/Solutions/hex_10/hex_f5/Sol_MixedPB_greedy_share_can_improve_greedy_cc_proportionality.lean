-- Prove2me | solution 1 for MixedPB.greedy_share_can_improve_greedy_cc_proportionality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:42:03.24526+00:00
-- url     : https://prove2.me/submissions/51750259-0133-409d-83ca-eaf0837d9855

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

open MixedPB

namespace GCCMix

/-- One voter approving two projects of cost `1/4`; budget `1`. -/
noncomputable def inst : Instance 1 (Fin 2) where
  budget := 1
  approvals := fun _ => Finset.univ
  cost := fun _ => 1 / 4
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun _ => by norm_num
  support_nonempty := fun _ => ⟨0, by simp⟩

lemma hc0 (p : Fin 2) : inst.cost p = 1 / 4 := rfl
lemma hcs (S : Finset (Fin 2)) : costSet inst S = S.card * (1 / 4) := by simp [costSet, inst]
lemma fin2 (q : Fin 2) : q = 0 ∨ q = 1 := by fin_cases q <;> simp

/-- Any Greedy run at budget `1/2` from `S` ends at `univ`. -/
lemma greedy_univ (S T : Finset (Fin 2)) (h : GreedyRun inst (1 / 2) .standard S T) :
    T = Finset.univ := by
  induction h with
  | stop S hstop =>
      by_contra hne
      obtain ⟨q, hq⟩ : ∃ q, q ∉ S := by
        by_contra hall; push_neg at hall
        exact hne (Finset.eq_univ_of_forall hall)
      have := hstop q hq
      rw [hcs, hc0] at this
      have hcard : S.card ≤ 1 := by
        have : S ⊆ Finset.univ.erase q := fun x hx => Finset.mem_erase.mpr ⟨fun h => hq (h ▸ hx), by simp⟩
        have := Finset.card_le_card this
        simpa using this
      have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      linarith
  | stop_early _ _ hv _ _ => cases hv
  | step_early _ _ _ hv _ _ _ _ => cases hv
  | step_standard _ _ _ _ _ _ ih => exact ih

/-- GreedyCC from `univ` stays at `univ`. -/
lemma cc_univ (T : Finset (Fin 2)) (h : GreedyCCRun inst 1 Finset.univ T) : T = Finset.univ := by
  cases h with
  | stop _ _ => rfl
  | step _ _ p _ haff _ _ => exact absurd (Finset.mem_univ p) haff.1

end GCCMix

open GCCMix in
theorem solution : ∃ (n : ℕ) (I : Instance n (Fin 2)),
    I.budget = 1 ∧
    (∀ Q, IsGreedyCCOutcome I I.budget ∅ Q → ¬ EJRPlus I (1 / 2) Q) ∧
    (∃ T Q, IsGreedyOutcome I .standard (I.budget / 2) ∅ T ∧ IsGreedyCCOutcome I I.budget T Q) ∧
    (∀ T Q, IsGreedyOutcome I .standard (I.budget / 2) ∅ T → IsGreedyCCOutcome I I.budget T Q →
      ∀ α, EJRPlus I α Q) := by
  have hb : inst.budget = 1 := rfl
  refine ⟨1, inst, rfl, ?_, ?_, ?_⟩
  · -- pure GreedyCC: a singleton outcome
    intro Q hQ hEJR
    rw [hb] at hQ
    have key : ∀ S T, GreedyCCRun inst 1 S T → S = ∅ → T.card = 1 := by
      intro S T h
      cases h with
      | stop _ hstop =>
          intro hS; subst hS
          rcases hstop with hex | hall
          · have := hex 0 (by simp); rw [hcs, hc0] at this; norm_num at this
          · obtain ⟨x, hx⟩ := hall 0; simp at hx
      | step _ _ p _ _ _ hrest =>
          intro hS; subst hS
          simp only [insert_empty_eq] at hrest
          cases hrest with
          | stop _ _ => simp
          | step _ _ q hunrep _ _ _ =>
              exfalso
              obtain ⟨i, hi⟩ := hunrep
              simp [inst] at hi
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp (key ∅ Q hQ rfl)
    set q : Fin 2 := if p = 0 then 1 else 0 with hq
    have hqp : q ≠ p := by rw [hq]; split_ifs with h <;> simp [h]; omega
    have hcommon : q ∈ commonApproved inst {0} \ {p} := by
      simp [commonApproved, inst, hqp]
    obtain ⟨i, _, hlt⟩ := hEJR {0} (by simp) q hcommon
    have hsat : costSatisfaction inst i {p} = 1 / 4 := by
      simp [costSatisfaction, costSet, inst]
    rw [hsat, hc0, hb] at hlt
    norm_num at hlt
  · -- existence of a mixed outcome
    rw [hb]
    have hS0 : MaxSupportAffordable inst (1 / 2) ∅ 0 :=
      ⟨⟨by simp, by rw [hcs, hc0]; norm_num⟩, fun q _ => by
        rcases fin2 q with rfl | rfl <;> simp [supporters, inst]⟩
    have hS1 : MaxSupportAffordable inst (1 / 2) {0} 1 :=
      ⟨⟨by simp, by rw [hcs, hc0]; norm_num⟩, fun q _ => by
        rcases fin2 q with rfl | rfl <;> simp [supporters, inst]⟩
    have hex : ExhaustiveAt inst (1 / 2) Finset.univ := fun q hq => absurd (Finset.mem_univ q) hq
    refine ⟨Finset.univ, Finset.univ, ?_, ?_⟩
    · norm_num
      refine GreedyRun.step_standard ∅ Finset.univ 0 rfl hS0 ?_
      simp only [insert_empty_eq]
      refine GreedyRun.step_standard {0} Finset.univ 1 rfl hS1 ?_
      have : (insert (1 : Fin 2) ({0} : Finset (Fin 2))) = Finset.univ := by decide
      rw [this]
      exact GreedyRun.stop _ hex
    · exact GreedyCCRun.stop _ (Or.inl fun q hq => absurd (Finset.mem_univ q) hq)
  · intro T Q hT hQ α
    rw [hb] at hT hQ
    norm_num at hT
    have hTu := greedy_univ ∅ T hT
    subst hTu
    have hQu := cc_univ Q hQ
    subst hQu
    intro N' _ p hp
    simp at hp
