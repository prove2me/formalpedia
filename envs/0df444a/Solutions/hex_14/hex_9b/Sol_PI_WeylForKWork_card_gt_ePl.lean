-- Prove2me | solution 1 for PI.WeylForKWork.card_gt_ePl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T11:37:45.06419+00:00
-- url     : https://prove2.me/submissions/2bfa1d71-c8d0-49fb-8836-e8a3a9bb8e23

import Definitions.hex_56.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_FormulaStep
import Definitions.hex_fb.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_Formula
import Theorems.hex_97.hex_f0.Thm_PI_WeylForKWork_eps_ePl
import Theorems.hex_7a.hex_c5.Thm_PI_WeylForKWork_eps_eMi
import Theorems.hex_28.hex_dd.Thm_PI_WeylForKWork_ePl_lt_iff
import Theorems.hex_83.hex_48.Thm_PI_WeylForKWork_ePl_inj
import Theorems.hex_48.hex_08.Thm_PI_WeylForKWork_prod_split
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
noncomputable section
namespace PI.WeylForKWork
open PI PI.UpqRep Matrix Finset
variable {N : ℕ}
private theorem exists_ePl_eq_of_true (ε : Fin N → Bool) (b : Fin N) (hb : ε b = true) :
    ∃ k, ePl ε k = b := by
  obtain ⟨x, rfl⟩ := (blk ε).surjective b
  rcases x with k | j
  · exact ⟨k, rfl⟩
  · have h2 : ε (blk ε (Sum.inr j)) = false := eps_eMi ε j
    rw [h2] at hb
    exact absurd hb (by decide)
end PI.WeylForKWork
end
end

set_option autoImplicit false
noncomputable section
open PI PI.WeylForKWork
open PI PI.UpqRep Matrix Finset
variable {N : ℕ}
namespace PI.WeylForKWork
theorem _root_.solution (ε : Fin N → Bool) (i : Fin (nPl ε)) :
    (univ.filter fun b => ePl ε i < b ∧ ε b = ε (ePl ε i)).card = nPl ε - 1 - (i : ℕ) := by
  have hs : (univ.filter fun b => ePl ε i < b ∧ ε b = ε (ePl ε i)) =
      (Finset.Ioi i).map ⟨ePl ε, show Function.Injective (ePl ε) from fun a b h => (ePl_inj ε a b).1 h⟩ := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_Ioi, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hb, he⟩
      rw [eps_ePl ε i] at he
      obtain ⟨k, rfl⟩ := exists_ePl_eq_of_true ε b he
      exact ⟨k, (ePl_lt_iff ε i k).1 hb, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(ePl_lt_iff ε i k).2 hk, by rw [eps_ePl ε i, eps_ePl ε k]⟩
  rw [hs, Finset.card_map, Fin.card_Ioi]
end PI.WeylForKWork
