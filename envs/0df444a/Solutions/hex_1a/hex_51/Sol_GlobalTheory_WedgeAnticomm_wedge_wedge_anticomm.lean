-- Prove2me | solution 1 for GlobalTheory.WedgeAnticomm.wedge_wedge_anticomm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:51:23.988376+00:00
-- url     : https://prove2.me/submissions/3b408551-94d6-4412-bcf1-519114219e8c

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Theorems.hex_c8.hex_a4.Thm_GlobalTheory_WedgeAnticomm_sgn_erase_of_mem
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.WedgeAnticomm
namespace GlobalTheory.WedgeAnticomm
theorem _root_.solution : ∀ {m : ℕ} (i k : Fin m) (w : Ext m),
    wedge i (wedge k w) = -wedge k (wedge i w) := by
  intro m i k w
  funext S
  simp only [wedge, Pi.neg_apply]
  by_cases hik : i = k
  · subst hik; simp
  by_cases hiS : i ∈ S
  · by_cases hkS : k ∈ S
    · have hk' : k ∈ S.erase i := Finset.mem_erase.2 ⟨Ne.symm hik, hkS⟩
      have hi' : i ∈ S.erase k := Finset.mem_erase.2 ⟨hik, hiS⟩
      rw [if_pos hiS, if_pos hk', if_pos hkS, if_pos hi', sgn_erase_of_mem k hiS,
        sgn_erase_of_mem i hkS, Finset.erase_right_comm]
      rcases lt_or_gt_of_ne hik with h | h
      · rw [if_pos h, if_neg (not_lt.2 h.le)]; ring
      · rw [if_neg (not_lt.2 h.le), if_pos h]; ring
    · have : k ∉ S.erase i := fun h => hkS (Finset.mem_of_mem_erase h)
      simp [hiS, hkS, this]
  · have : i ∉ S.erase k := fun h => hiS (Finset.mem_of_mem_erase h)
    simp [hiS, this]
end GlobalTheory.WedgeAnticomm
