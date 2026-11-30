-- Prove2me | solution 1 for Formalism.L2.SG.TriangularProducts.prod_PS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:26:20.576243+00:00
-- url     : https://prove2.me/submissions/54304e5a-819a-43a2-9e35-c805fad5b92b

import Mathlib
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_79.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TriangularProducts
import Theorems.hex_94.hex_b4.Thm_Formalism_L2_SG_TriangularProducts_prod_block
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TriangularProducts
namespace Formalism.L2.SG.TriangularProducts
theorem _root_.solution {M : Type*} [CommMonoid M] (F : ℕ → M) :
    ∀ S : List ℕ, ∏ q ∈ PS S, F (q.2 - q.1) = (S.map fun s => ∏ m ∈ Ico 1 s, F m ^ (s - m)).prod
  | [] => by simp [PS]
  | s :: S => by
    have hsplit : PS (s :: S) = (((range s) ×ˢ (range s)).filter (fun q => q.1 < q.2)).disjUnion
        ((PS S).image fun q => (q.1 + s, q.2 + s)) (by
          rw [Finset.disjoint_left]
          rintro ⟨a, b⟩ h1 h2
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
          simp only [Finset.mem_image, Prod.mk.injEq, Prod.exists] at h2
          obtain ⟨a', b', -, h3, -⟩ := h2
          omega) := by
      ext ⟨a, b⟩
      unfold PS
      rw [Finset.mem_disjUnion, Finset.mem_filter, Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.mk.injEq, List.sum_cons, bi,
        Prod.exists]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab, hbi⟩
        by_cases has : a < s
        · by_cases hbs : b < s
          · exact Or.inl ⟨⟨has, hbs⟩, hab⟩
          · rw [if_pos has, if_neg hbs] at hbi; omega
        · have hbs : ¬ b < s := by omega
          rw [if_neg has, if_neg hbs] at hbi
          exact Or.inr ⟨a - s, b - s, ⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨a', b', ⟨⟨ha', hb'⟩, hab', hbi'⟩, rfl, rfl⟩)
        · refine ⟨⟨by omega, by omega⟩, hab, ?_⟩
          rw [if_pos ha, if_pos hb]
        · refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
          rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel, hbi']
    rw [hsplit, Finset.prod_disjUnion, prod_block, Finset.prod_image (fun x _ y _ h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)), List.map_cons, List.prod_cons]
    congr 1
    rw [← solution F S]
    refine Finset.prod_congr rfl fun q _ => ?_
    congr 1
    omega
end Formalism.L2.SG.TriangularProducts
