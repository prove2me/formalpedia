-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.r_sameFlag_of_inS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:47:10.287637+00:00
-- url     : https://prove2.me/submissions/df49ebc9-7f57-4a07-9dbf-49e5b7f8524a

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Theorems.hex_8c.hex_3d.Thm_Formalism_MainNotions_BridgeLemma_r_Xa_mono
import Theorems.hex_84.hex_95.Thm_Formalism_MainNotions_BridgeLemma_r_e_mem
import Theorems.hex_04.hex_60.Thm_Formalism_MainNotions_BridgeLemma_r_Xa_r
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} (h : InSF F F') :
    FrobeniusProjectedBounds.SameFlag F F' := by
  have h1 : ∀ j, F'.fl.Xa j ≤ F.fl.Xa j := by
    intro j
    unfold FlagG.Xa
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    simp only [Set.mem_setOf_eq] at ha
    have hd : F'.fl.e a - F.fl.e a ∈ F.fl.Xa j := r_Xa_mono F.fl (le_of_lt ha) (h.1 a)
    have he : F.fl.e a ∈ F.fl.Xa j := r_e_mem F.fl a ha
    have hs : F'.fl.e a = (F'.fl.e a - F.fl.e a) + F.fl.e a := by abel
    rw [hs]
    exact add_mem hd he
  have h2 : ∀ j, F.fl.Xa j ≤ F'.fl.Xa j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      unfold FlagG.Xa
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simp only [Set.mem_setOf_eq] at ha
      have hd : F'.fl.e a - F.fl.e a ∈ F'.fl.Xa j := r_Xa_mono F'.fl (le_of_lt ha) (ih a.val ha (h.1 a))
      have he : F'.fl.e a ∈ F'.fl.Xa j := r_e_mem F'.fl a ha
      have hs : F.fl.e a = F'.fl.e a - (F'.fl.e a - F.fl.e a) := by abel
      rw [hs]
      exact sub_mem he hd
  have key : ∀ j, F'.fl.Xa j = F.fl.Xa j := fun j => le_antisymm (h1 j) (h2 j)
  have hX : F'.fl.X = F.fl.X := by rw [← r_Xa_r F'.fl, ← r_Xa_r F.fl, key]
  unfold FrobeniusProjectedBounds.SameFlag
  refine ⟨fun j => key j, ?_⟩
  show F'.fl.Xplus = F.fl.Xplus
  unfold FlagG.Xplus
  rw [hX]
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_singleton_le_iff_mem]
    have hs : F'.fl.z = (F'.fl.z - F.fl.z) + F.fl.z := by abel
    rw [hs]
    exact add_mem (Submodule.mem_sup_left h.2) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_singleton_le_iff_mem]
    have hs : F.fl.z = F'.fl.z - (F'.fl.z - F.fl.z) := by abel
    rw [hs]
    exact sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) (Submodule.mem_sup_left h.2)
end Formalism.MainNotions.BridgeLemma
