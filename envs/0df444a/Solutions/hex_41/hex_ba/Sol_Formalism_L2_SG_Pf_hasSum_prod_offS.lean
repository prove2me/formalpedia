-- Prove2me | solution 1 for Formalism.L2.SG.Pf.hasSum_prod_offS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:55:45.793457+00:00
-- url     : https://prove2.me/submissions/a07a4626-993a-460a-81fd-18f336bf1b64

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.SupportG
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {P : Type*} {C : P → Type*}
set_option maxHeartbeats 800000
namespace Formalism.L2.SG.Pf
theorem _root_.solution [DecidableEq P] (θ0 : ∀ p, C p) (f : ∀ p, C p → ℂ) (a : P → ℂ) (S : Finset P)
    (hf : ∀ p ∈ S, HasSum (f p) (a p)) (hn : ∀ p ∈ S, Summable fun c => ‖f p c‖) :
    HasSum (fun θ : OffS θ0 S => ∏ p ∈ S, f p (θ.1 p)) (∏ p ∈ S, a p) ∧
      Summable (fun θ : OffS θ0 S => ‖∏ p ∈ S, f p (θ.1 p)‖) := by
  revert hf hn
  refine Finset.induction_on S ?_ ?_
  · intro _ _
    haveI : Unique (OffS θ0 (∅ : Finset P)) :=
      { default := ⟨θ0, fun _ _ => rfl⟩
        uniq := fun θ => Subtype.ext (funext fun p => θ.2 p (Finset.notMem_empty p)) }
    simp only [Finset.prod_empty, norm_one]
    exact ⟨by simpa using hasSum_fintype (fun _ : OffS θ0 (∅ : Finset P) => (1 : ℂ)),
      (hasSum_fintype _).summable⟩
  · intro q S hq ih hf hn
    obtain ⟨ihs, ihn⟩ := ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
      (fun p hp => hn p (Finset.mem_insert_of_mem hp))
    have hqS : q ∈ insert q S := Finset.mem_insert_self q S
    let e : C q × OffS θ0 S ≃ OffS θ0 (insert q S) :=
      { toFun := fun x => ⟨Function.update x.2.1 q x.1, fun p hp => by
          have hpq : p ≠ q := fun h => hp (h ▸ hqS)
          rw [Function.update_of_ne hpq]
          exact x.2.2 p (fun h => hp (Finset.mem_insert_of_mem h))⟩
        invFun := fun θ => (θ.1 q, ⟨Function.update θ.1 q (θ0 q), fun p hp => by
          by_cases hpq : p = q
          · subst hpq
            rw [Function.update_self]
          · rw [Function.update_of_ne hpq]
            exact θ.2 p (by simp [hpq, hp])⟩)
        left_inv := fun x => by
          refine Prod.ext (Function.update_self _ _ _) (Subtype.ext (funext fun p => ?_))
          by_cases hpq : p = q
          · subst hpq
            simp only [Function.update_self]
            exact (x.2.2 p hq).symm
          · simp only [Function.update_of_ne hpq]
        right_inv := fun θ => Subtype.ext (funext fun p => by
          by_cases hpq : p = q
          · subst hpq
            simp only [Function.update_self]
          · simp only [Function.update_of_ne hpq]) }
    have key : ∀ x : C q × OffS θ0 S,
        (∏ p ∈ insert q S, f p ((e x).1 p)) = f q x.1 * ∏ p ∈ S, f p (x.2.1 p) := by
      intro x
      rw [Finset.prod_insert hq]
      have h1 : (e x).1 q = x.1 := Function.update_self _ _ _
      have h2 : ∀ p ∈ S, (e x).1 p = x.2.1 p := fun p hp =>
        Function.update_of_ne (fun h : p = q => hq (h ▸ hp)) _ _
      rw [h1, Finset.prod_congr rfl (fun p hp => by rw [h2 p hp])]
    have hsm : Summable fun x : C q × OffS θ0 S => ‖f q x.1 * ∏ p ∈ S, f p (x.2.1 p)‖ :=
      Summable.mul_norm (f := f q) (g := fun θ : OffS θ0 S => ∏ p ∈ S, f p (θ.1 p)) (hn q hqS) ihn
    have hm := HasSum.mul (f := f q) (g := fun θ : OffS θ0 S => ∏ p ∈ S, f p (θ.1 p)) (hf q hqS) ihs
      hsm.of_norm
    rw [Finset.prod_insert hq]
    constructor
    · exact e.hasSum_iff.mp (by simpa only [Function.comp_def, key] using hm)
    · exact e.summable_iff.mp (by simpa only [Function.comp_def, key] using hsm)
end Formalism.L2.SG.Pf
