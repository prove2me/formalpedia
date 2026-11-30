-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.card_complement_index_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:39:18.689144+00:00
-- url     : https://prove2.me/submissions/6175aea2-2b92-4373-9b4c-f7b35acc54af

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_5f.hex_fb.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_first_columns_card
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {r k : ℕ} (h : r ≤ k) (hr : 1 ≤ r) : (II r k).card = r * (k - r) := by
  have hAc : (Ifirst r k).card = r := first_columns_card h
  have hbij : (II r k).card =
      ((powersetCard (r - 1) (Ifirst r k)) ×ˢ (powersetCard 1 (Ifirst r k)ᶜ)).card := by
    refine Finset.card_nbij' (fun I => (I ∩ Ifirst r k, I \ Ifirst r k)) (fun ST => ST.1 ∪ ST.2) ?_ ?_ ?_ ?_
    · intro I hI
      have hI' := Finset.mem_coe.1 hI
      rw [II, Finset.mem_filter] at hI'
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, hI'.2.2⟩,
        Finset.mem_powersetCard.2 ⟨?_, ?_⟩⟩)
      · intro x hx
        exact Finset.mem_compl.2 (Finset.mem_sdiff.1 hx).2
      · have := Finset.card_inter_add_card_sdiff I (Ifirst r k)
        show (I \ Ifirst r k).card = 1
        omega
    · intro ST hST
      have hST' := Finset.mem_product.1 (Finset.mem_coe.1 hST)
      obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hST'.1
      obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 hST'.2
      have hdisj : Disjoint ST.1 ST.2 := by
        rw [Finset.disjoint_left]
        intro x hx hx2
        exact (Finset.mem_compl.1 (h3 hx2)) (h1 hx)
      have hint : (ST.1 ∪ ST.2) ∩ Ifirst r k = ST.1 := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxA⟩
          · exact hx
          · exact absurd hxA (Finset.mem_compl.1 (h3 hx))
        · intro hx; exact ⟨Or.inl hx, h1 hx⟩
      refine Finset.mem_coe.2 ?_
      rw [II, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · show (ST.1 ∪ ST.2).card = r
        rw [Finset.card_union_of_disjoint hdisj]; omega
      · show ((ST.1 ∪ ST.2) ∩ Ifirst r k).card = r - 1
        rw [hint, h2]
    · intro I _
      show (I ∩ Ifirst r k) ∪ (I \ Ifirst r k) = I
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      tauto
    · intro ST hST
      have hST' := Finset.mem_product.1 (Finset.mem_coe.1 hST)
      obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hST'.1
      obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 hST'.2
      show ((ST.1 ∪ ST.2) ∩ Ifirst r k, (ST.1 ∪ ST.2) \ Ifirst r k) = ST
      refine Prod.ext ?_ ?_
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxA⟩
          · exact hx
          · exact absurd hxA (Finset.mem_compl.1 (h3 hx))
        · intro hx; exact ⟨Or.inl hx, h1 hx⟩
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxA⟩
          · exact absurd (h1 hx) hxA
          · exact hx
        · intro hx; exact ⟨Or.inr hx, Finset.mem_compl.1 (h3 hx)⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hAc, Finset.card_compl,
    Fintype.card_fin, hAc, Nat.choose_one_right]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  simp [Nat.choose_succ_self_right]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
