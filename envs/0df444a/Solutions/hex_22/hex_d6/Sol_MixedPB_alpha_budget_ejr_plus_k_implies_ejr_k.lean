-- Prove2me | solution 1 for MixedPB.alpha_budget_ejr_plus_k_implies_ejr_k
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:11:02.882602+00:00
-- url     : https://prove2.me/submissions/0f6b7581-bd46-48e8-85a6-1e430c9d27ac

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

open MixedPB in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (k : ℕ) (Pstar : Finset P) :
    EJRPlusK I α k Pstar → EJRk I α k Pstar := by
  intro h N' T hcoh
  by_cases hc : (T.card : ℤ) - k < ((T ∩ Pstar).card : ℤ)
  · exact Or.inl hc
  · right
    push Not at hc
    have hsd : k ≤ (T \ Pstar).card := by
      have := Finset.card_sdiff_add_card_inter T Pstar
      omega
    obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq hsd
    have hQ' : Q ⊆ commonApproved I N' \ Pstar := fun x hx => by
      have := hQ hx
      rw [Finset.mem_sdiff] at this ⊢
      exact ⟨hcoh.2.1 this.1, this.2⟩
    obtain ⟨i, hi, hlt⟩ := h N' hcoh.1 Q hQ' hQc
    refine ⟨i, hi, Q, ?_, hQc.le, ?_⟩
    · intro x hx
      have := hQ' hx
      rw [Finset.mem_sdiff] at this ⊢
      exact ⟨(Finset.mem_filter.1 this.1).2 i hi, this.2⟩
    · have := hcoh.2.2
      linarith
