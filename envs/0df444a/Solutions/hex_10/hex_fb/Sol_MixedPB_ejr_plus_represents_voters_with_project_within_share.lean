-- Prove2me | solution 1 for MixedPB.ejr_plus_represents_voters_with_project_within_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:04:51.906596+00:00
-- url     : https://prove2.me/submissions/c35d26ac-392b-4cf7-b59b-c1c7152bd648

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation

set_option autoImplicit false

namespace MixedPB
namespace EJRPlusRep

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- The voters who approve some project costing at most `α B / n`. -/
noncomputable def shareVoters (I : Instance n P) (α : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ q ∈ I.approvals i, I.cost q ≤ α * I.budget / n

lemma covered (I : Instance n P) (α : ℝ) (W : Finset P) (h : EJRPlus I α W) :
    shareVoters I α ⊆ representedVoters I W := by
  intro i hi
  simp only [shareVoters, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨q, hq, hc⟩ := hi
  simp only [representedVoters, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hqW : q ∈ W
  · exact ⟨q, Finset.mem_inter.mpr ⟨hq, hqW⟩⟩
  · have hmem : q ∈ commonApproved I {i} \ W := by
      simp [commonApproved, hq, hqW]
    obtain ⟨j, hj, hlt⟩ := h {i} (Finset.singleton_nonempty i) q hmem
    rw [Finset.mem_singleton] at hj
    subst hj
    simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hlt
    by_contra hne
    have he : W ∩ I.approvals j = ∅ := by
      rw [Finset.inter_comm]; exact Finset.not_nonempty_iff_eq_empty.mp hne
    have h0 : costSatisfaction I j W = 0 := by
      unfold costSatisfaction costSet; rw [he]; simp
    rw [h0, zero_add] at hlt
    linarith

end EJRPlusRep
end MixedPB

open MixedPB MixedPB.EJRPlusRep in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (W : Finset P) (h : EJRPlus I α W) :
    (∀ i, ∀ q ∈ I.approvals i, I.cost q ≤ α * I.budget / n → (I.approvals i ∩ W).Nonempty) ∧
    ((Finset.univ.filter fun i => ∃ q ∈ I.approvals i, I.cost q ≤ α * I.budget / n).card : ℝ)
        / n ≤ representedFraction I W := by
  have hsub := covered I α W h
  constructor
  · intro i q hq hc
    have hi : i ∈ shareVoters I α := by
      simp only [shareVoters, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨q, hq, hc⟩
    have := hsub hi
    simpa [representedVoters] using this
  · unfold representedFraction
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact_mod_cast Finset.card_le_card hsub
