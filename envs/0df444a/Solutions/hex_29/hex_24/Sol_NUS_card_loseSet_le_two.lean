-- Prove2me | solution 1 for NUS.card_loseSet_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:50:21.342947+00:00
-- url     : https://prove2.me/submissions/17e9a66d-4c05-4a6e-815a-c5867d8c539b

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_22.hex_66.Thm_NUS_sym2_card_le
import Theorems.hex_12.hex_02.Thm_NUS_mem_covSet
import Theorems.hex_e5.hex_58.Thm_NUS_mem_coveredSet
import Theorems.hex_54.hex_9f.Thm_NUS_eq_of_mem_loseSet
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace NUS
theorem _root_.solution {R : Finset (Configuration V)}
    (hj : Set.InjOn Configuration.j (R : Set (Configuration V))) (σ ω : V → Bool) (u : V) :
    (loseSet R σ ω u).card ≤ 2 := by
  by_cases hc : ∃ c ∈ R, c.j = u
  · obtain ⟨c, hcR, hcj⟩ := hc
    refine sym2_card_le c.τ _ fun v hv => ?_
    have hv1 : v ∈ coveredSet R σ ω := (Finset.mem_sdiff.mp hv).1
    obtain ⟨hoff, w, hw, hww⟩ := mem_coveredSet.mp hv1
    have hwu : w = u := eq_of_mem_loseSet hv hw hww
    subst hwu
    obtain ⟨c', hc'R, hvτ, hc'j⟩ := mem_covSet.mp hw
    have hcc : c' = c := hj hc'R hcR (hc'j.trans hcj.symm)
    exact hcc ▸ hvτ
  · have hempty : loseSet R σ ω u = ∅ := by
      rw [loseSet, Finset.sdiff_eq_empty_iff_subset]
      intro v hv
      obtain ⟨hoff, w, hw, hww⟩ := mem_coveredSet.mp hv
      refine mem_coveredSet.mpr ⟨hoff, w, hw, ?_⟩
      have hne : w ≠ u := by
        intro h
        subst h
        obtain ⟨c', hc'R, _, hc'j⟩ := mem_covSet.mp hw
        exact hc ⟨c', hc'R, hc'j⟩
      rwa [Function.update_of_ne hne]
    rw [hempty]
    simp
end NUS
