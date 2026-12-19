-- Prove2me | solution 1 for MixedPB.ejr_plus_implies_ejr1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:27:07.885117+00:00
-- url     : https://prove2.me/submissions/c10ed0b8-733d-44e1-94b3-9f022a437b4f

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (Pstar : Finset P) (h : EJRPlus I α Pstar) :
    EJR1 I α Pstar := by
  intro N' T ⟨hne, hT, hcost⟩
  by_cases hsub : T ⊆ Pstar
  · exact Or.inl hsub
  · right
    obtain ⟨p, hpT, hpP⟩ := Finset.not_subset.1 hsub
    have hpc : p ∈ commonApproved I N' := hT hpT
    obtain ⟨i, hi, hlt⟩ := h N' hne p (Finset.mem_sdiff.2 ⟨hpc, hpP⟩)
    have hpa : p ∈ I.approvals i := by
      simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and] at hpc
      exact hpc i hi
    exact ⟨i, hi, p, Finset.mem_sdiff.2 ⟨hpa, hpP⟩, lt_of_le_of_lt hcost hlt⟩
