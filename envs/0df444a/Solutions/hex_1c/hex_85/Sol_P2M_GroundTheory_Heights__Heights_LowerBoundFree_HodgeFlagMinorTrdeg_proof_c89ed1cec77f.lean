-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_proof_c89ed1cec77f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:07:51.175756+00:00
-- url     : https://prove2.me/submissions/d65ba8cf-16a8-4e91-a9c1-b5af4018477d

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
import Theorems.hex_83.hex_03.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_eq_zero_of_block_89046473b672
import Theorems.hex_b4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_zero_block_767b806c9100
import Theorems.hex_26.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_ratio_A_b27be88f7781
import Theorems.hex_ac.hex_07.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_ratio_D_0bd638ab16fd
import Theorems.hex_59.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_z_indep_bb0f0267505c
import Theorems.hex_14.hex_62.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_leadMinor_ne_zero_78bef2b292e4
import Theorems.hex_57.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_pivotMinor_eq_flagMinor_63644bd2805c
import Theorems.hex_6b.hex_95.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_card_pivotIdx_e9244e73c351
import Theorems.hex_07.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_flag_mem_058c69bf0c66
import Theorems.hex_9c.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_trdeg_adjoin_eq_8f9df9adb88f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
theorem _root_.solution : HodgeFlagMinorTrdeg.Statement := by
  intro F _ Ψ _ n j h
  classical
  have hadj : IntermediateField.adjoin F (Set.range (flagMinorRatio0 F Ψ n j)) =
      IntermediateField.adjoin F (Set.range (z F Ψ h)) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨τ, i, S⟩, rfl⟩
      refine FlagRatioTrdeg.flag_mem F (genMat0Fr F Ψ n j τ) _ (leadMinor_ne_zero F Ψ h τ) (fun a b hab => ?_) i S
      by_cases hb : (b : ℕ) < j
      · rw [ratio_A F Ψ h τ ⟨a, by omega⟩ ⟨b, hb⟩ hab a b rfl rfl]
        exact IntermediateField.subset_adjoin F _ ⟨Sum.inl (τ, ⟨⟨a, by omega⟩, ⟨⟨b, hb⟩, hab⟩⟩), rfl⟩
      · by_cases ha : j ≤ (a : ℕ)
        · have h1 : (a : ℕ) - j < n - j - 1 := by have := a.2; omega
          have h2 : (b : ℕ) - j < n - j := by have := b.2; omega
          have h3 : (a : ℕ) - j < (b : ℕ) - j := by omega
          rw [ratio_D F Ψ h τ ⟨a - j, h1⟩ ⟨b - j, h2⟩ h3 a b (by simp; omega) (by simp; omega)]
          exact IntermediateField.subset_adjoin F _ ⟨Sum.inr (τ, ⟨⟨a - j, h1⟩, ⟨⟨b - j, h2⟩, h3⟩⟩), rfl⟩
        · rw [pivotMinor_eq_zero_of_block _ (zero_block F Ψ τ) a b (by omega) (by omega), zero_div]
          exact IntermediateField.zero_mem _
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨(⟨τ, a, b, hab⟩ | ⟨τ, a, b, hab⟩), rfl⟩
      · let A : Fin (n - 1) := ⟨a, by have := a.2; omega⟩
        let B : Fin n := Fin.castLE h b
        have hAB : (A : ℕ) ≤ B := by simp only [A, B, Fin.val_castLE]; omega
        refine IntermediateField.subset_adjoin F _ ⟨(τ, ⟨A, ⟨_, card_image_pivotCols A B hAB⟩⟩), ?_⟩
        simp only [flagMinorRatio0, z, Sum.elim_inl]
        rw [← pivotMinor_eq_flagMinor _ A B hAB]
        exact ratio_A F Ψ h τ a b hab A B rfl (by simp [B])
      · let A : Fin (n - 1) := ⟨j + a, by have := a.2; omega⟩
        let B : Fin n := ⟨j + b, by have := b.2; omega⟩
        have hAB : (A : ℕ) ≤ B := by simp only [A, B]; omega
        refine IntermediateField.subset_adjoin F _ ⟨(τ, ⟨A, ⟨_, card_image_pivotCols A B hAB⟩⟩), ?_⟩
        simp only [flagMinorRatio0, z, Sum.elim_inr]
        rw [← pivotMinor_eq_flagMinor _ A B hAB]
        exact ratio_D F Ψ h τ a b hab A B rfl rfl
  rw [hadj, FlagRatioTrdeg.trdeg_adjoin_eq (z_indep F Ψ h), Cardinal.mk_fintype, Fintype.card_sum,
    FlagRatioTrdeg.card_pivotIdx, FlagRatioTrdeg.card_pivotIdx, ← mul_add]
  rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
