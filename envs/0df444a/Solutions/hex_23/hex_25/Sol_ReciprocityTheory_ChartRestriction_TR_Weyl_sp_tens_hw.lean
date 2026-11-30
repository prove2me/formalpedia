-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.sp_tens_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:24:12.637147+00:00
-- url     : https://prove2.me/submissions/1c325579-afd8-4b25-90bc-d4bdf5860eb2

import Definitions.hex_81.hex_66.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_Statement
import Definitions.hex_b0.hex_7e.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitD
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_a6.hex_d2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SpBlkSurj
import Theorems.hex_8f.hex_58.Thm_P2M_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_blk_surj__5001303031fa
import Theorems.hex_58.hex_47.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_blk_strictMono
import Theorems.hex_a0.hex_de.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_units_false
import Theorems.hex_a0.hex_b7.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_units_true


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS.S7
open Matrix TensorProduct ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution (Λ' : Fin n → ℝ) (T1 : KType (fun _ : Fin (cnt ε true) => true) (fun r => Λ' (blk ε true r)))
    (T2 : KType (fun _ : Fin (cnt ε false) => true) (fun r => Λ' (blk ε false r))) :
    Formalism.REAL.KHighest ε (sp_rep T1 T2).units Λ' (T1.w ⊗ₜ[ℂ] T2.w) := by
  refine ⟨fun a => ?_, fun a b hab he => ?_⟩
  · cases hc : ε a
    · obtain ⟨r, rfl⟩ := sp_blk_surj' ε false a hc
      rw [sp_units_false, TensorProduct.map_tmul, LinearMap.id_apply]
      show T1.w ⊗ₜ (T2.dτ (single r r 1) T2.w) = _
      rw [T2.w_wt r, TensorProduct.tmul_smul]; rfl
    · obtain ⟨r, rfl⟩ := sp_blk_surj' ε true a hc
      rw [sp_units_true, TensorProduct.map_tmul, LinearMap.id_apply]
      show (T1.dτ (single r r 1) T1.w) ⊗ₜ T2.w = _
      rw [T1.w_wt r, ← TensorProduct.smul_tmul']; rfl
  · cases hc : ε a
    · obtain ⟨r, rfl⟩ := sp_blk_surj' ε false a hc
      obtain ⟨s, rfl⟩ := sp_blk_surj' ε false b (he ▸ hc)
      have hrs : r < s := (blk_strictMono ε false).lt_iff_lt.mp hab
      rw [sp_units_false, TensorProduct.map_tmul, LinearMap.id_apply]
      show T1.w ⊗ₜ (T2.dτ (single r s 1) T2.w) = 0
      rw [T2.w_hw r s hrs rfl, TensorProduct.tmul_zero]
    · obtain ⟨r, rfl⟩ := sp_blk_surj' ε true a hc
      obtain ⟨s, rfl⟩ := sp_blk_surj' ε true b (he ▸ hc)
      have hrs : r < s := (blk_strictMono ε true).lt_iff_lt.mp hab
      rw [sp_units_true, TensorProduct.map_tmul, LinearMap.id_apply]
      show (T1.dτ (single r s 1) T1.w) ⊗ₜ T2.w = 0
      rw [T1.w_hw r s hrs rfl, TensorProduct.zero_tmul]
end ReciprocityTheory.ChartRestriction.TR.Weyl
