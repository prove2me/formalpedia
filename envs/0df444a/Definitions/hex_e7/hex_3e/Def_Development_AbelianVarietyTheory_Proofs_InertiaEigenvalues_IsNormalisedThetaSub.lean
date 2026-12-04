-- Prove2me | Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T12:32:50.16514+00:00
-- url     : https://prove2.me/theorems/e73e5a03-0494-5df3-8cf6-f68e057af089
-- title:
--   Is Normalised Theta Sub
-- statement:
--   Definitions and structural lemmas for Is Normalised Theta Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsNormalisedThetaSub.lean

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_0c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GlRelNegTAndQdet
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_f9.hex_a7.Thm_GlobalTheory_CapAdInv_cap_commute_rt_infGL
import Theorems.hex_91.hex_91.Thm_GlobalTheory_CapAdInv_qdet_semiconj
import Theorems.hex_f9.hex_db.Thm_GlobalTheory_CapAdInv_rt_lie
import Theorems.hex_1d.hex_32.Thm_GlobalTheory_CapelliNegT_glRel_negT_and_qdet
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_2e.hex_fb.Thm_GlobalTheory_CuspRep_atEmb_conj
import Theorems.hex_30.hex_fa.Thm_GlobalTheory_CuspRep_continuous_conjFin
import Theorems.hex_a3.hex_d7.Thm_GlobalTheory_CuspRep_continuous_infEq
import Theorems.hex_2d.hex_f3.Thm_GlobalTheory_CuspRep_eq_conjSrc
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_CuspRep_glRel_Eop
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_CuspRep_lieS_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_3b.hex_d8.Thm_GlobalTheory_CuspRep_thetaGL_val
import Theorems.hex_1b.hex_5e.Thm_GlobalTheory_CuspRep_toUnits_conj_PhiK
import Theorems.hex_22.hex_f0.Thm_GlobalTheory_CuspRep_val_mem_invSet
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_1d.hex_15.Thm_GlobalTheory_UnitaryBC_conjAd_algebraMap
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped ContDiff
namespace GlobalTheory.ThetaPull
section Ring
variable {R S : Type} [CommRing R] [CommRing S] {a : ℕ}
theorem phi_mul_apply (M : Matrix (Fin a) (Fin a) R) (i j : Fin a) :
    (GlobalTheory.Tw.Phi a R * M * (GlobalTheory.Tw.Phi a R)ᵀ) i j = (-1) ^ ((i : ℕ) + j) * M i.rev j.rev := by
  have h : ∀ (k : Fin a) (f : Fin a → R), ∑ l, GlobalTheory.Tw.Phi a R k l * f l = (-1) ^ (k : ℕ) * f k.rev := fun k f => by
    rw [Finset.sum_eq_single k.rev]
    · rw [GlobalTheory.Tw.Phi, Matrix.of_apply, if_pos (by rw [Fin.val_rev]; omega)]
    · intro l _ hl
      rw [GlobalTheory.Tw.Phi, Matrix.of_apply, if_neg (fun h => hl (Fin.ext (by rw [Fin.val_rev]; omega))), zero_mul]
    · simp
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, mul_comm _ (GlobalTheory.Tw.Phi a R j _)]
  rw [h, Matrix.mul_apply, h, pow_add]
  ring
theorem thetaGL_apply (c : R →+* R) (g : GL (Fin a) R) (i j : Fin a) :
    (thetaGL a c g).val i j = (-1) ^ ((i : ℕ) + j) * c ((g⁻¹).val j.rev i.rev) :=
  phi_mul_apply _ i j
theorem map_thetaGL (p : R →+* S) (c : R →+* R) (c' : S →+* S) (h : ∀ x, p (c x) = c' (p x)) (g : GL (Fin a) R) :
    GeneralLinearGroup.map p (thetaGL a c g) = thetaGL a c' (GeneralLinearGroup.map p g) := by
  ext i j
  rw [thetaGL_apply, ← map_inv]
  change p ((thetaGL a c g).val i j) = _ * c' (p _)
  rw [thetaGL_apply, map_mul, h]
  simp
theorem sign_rev (i j : Fin a) : (-1 : R) ^ ((i : ℕ) + j) * (-1) ^ ((j.rev : ℕ) + i.rev) = 1 := by
  rw [← pow_add]
  exact Even.neg_one_pow ⟨a - 1, by rw [Fin.val_rev, Fin.val_rev]; omega⟩
theorem thetaGL_thetaGL (c : R →+* R) (h : ∀ x, c (c x) = x) (g : GL (Fin a) R) : thetaGL a c (thetaGL a c g) = g := by
  ext i j
  rw [thetaGL_apply, ← map_inv, thetaGL_apply, inv_inv, map_mul, h, Fin.rev_rev, Fin.rev_rev, map_pow, map_neg, map_one,
    ← mul_assoc, sign_rev, one_mul]
theorem continuous_thetaGL [TopologicalSpace R] [IsTopologicalRing R] (c : R →+* R) (h : Continuous c) :
    Continuous (thetaGL a c) := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · simp only [Function.comp_apply, thetaGL_apply]
    exact continuous_const.mul (h.comp (Units.continuous_coe_inv.matrix_elem _ _))
  · simp only [← map_inv, thetaGL_apply, inv_inv]
    exact continuous_const.mul (h.comp (Units.continuous_val.matrix_elem _ _))
end Ring
section Inverse
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
def invL (x : Lie E a) : Lie E a := toL (Matrix.of x)⁻¹
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in

theorem invL_smooth : (∀ x ∈ invSet E a, ContDiffAt ℝ ∞ invL x) ∧
    HasFDerivAt (invL : Lie E a → Lie E a) (-ContinuousLinearMap.id ℝ _) (oneL E a) := by
  let e : Lie E a ≃L[ℝ] Matrix (Fin a) (Fin a) (Cinf E) := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have : CompleteSpace (Matrix (Fin a) (Fin a) (Cinf E)) := FiniteDimensional.complete ℝ _
  have h : (invL : Lie E a → Lie E a) = e.symm ∘ Ring.inverse ∘ e := funext fun x =>
    Matrix.nonsing_inv_eq_ringInverse (Matrix.of x)
  rw [h]
  refine ⟨fun x hx => e.symm.contDiff.contDiffAt.comp _ (ContDiffAt.comp _ ?_ e.contDiff.contDiffAt), ?_⟩
  · obtain ⟨u, hu⟩ := hx
    have := contDiffAt_ringInverse ℝ (n := ∞) u
    rw [hu] at this
    exact this
  · have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (Matrix (Fin a) (Fin a) (Cinf E))ˣ)
    have h2 := e.symm.hasFDerivAt.comp (oneL E a) (HasFDerivAt.comp (oneL E a) (f := e) h1 e.hasFDerivAt)
    refine h2.congr_fderiv ?_
    ext1 x
    simp only [inv_one, Units.val_one, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, one_mul, mul_one, map_neg, ContinuousLinearMap.id_apply]
    rfl
def adjL : Lie E a →L[ℝ] Lie E a :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => toL (GlobalTheory.Tw.Phi a (Cinf E) * (Matrix.of X)ᴴ * (GlobalTheory.Tw.Phi a (Cinf E))ᵀ)
      map_add' := fun X Y => by
        rw [show Matrix.of (X + Y) = Matrix.of X + Matrix.of Y from rfl, Matrix.conjTranspose_add, mul_add, add_mul]; rfl
      map_smul' := fun t X => by
        rw [show Matrix.of (t • X) = t • Matrix.of X from rfl, Matrix.conjTranspose_smul, star_trivial, Matrix.mul_smul,
          Matrix.smul_mul]; rfl }
theorem toL_thetaGL (y : GL (Fin a) (Cinf E)) :
    toL (thetaGL a (starRingEnd (Cinf E)) y).val = adjL (invL (toL y.val)) := by
  rw [thetaGL_val]; rfl
end Inverse
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
abbrev cFin (E : Type) [Field E] [NumberField E] [IsCMField E] : Af E →+* Af E :=
  conjFin (IsCMField.complexConj E).toRingEquiv
theorem pInf_conjAd (x : Ad E) : pInf E (conjAd E x) = starRingEnd (Cinf E) (pInf E x) := (infEq E).symm_apply_apply _
theorem pFin_conjAd (x : Ad E) : pFin E (conjAd E x) = cFin E (pFin E x) := rfl
theorem conjSrc_conjSrc (v : HeightOneSpectrum (𝓞 E)) :
    conjSrc (IsCMField.complexConj E).toRingEquiv (conjSrc (IsCMField.complexConj E).toRingEquiv v) = v :=
  (eq_conjSrc fun x => by
    rw [← conjPl_conjSrc (IsCMField.complexConj E).toRingEquiv v ((IsCMField.complexConj E).toRingEquiv x)]
    exact congrArg _ (IsCMField.complexConj_apply_apply E x)).symm
theorem cFin_cFin (x : Af E) : cFin E (cFin E x) = x := by
  have key : ∀ (v w : HeightOneSpectrum (𝓞 E)) (_ : w = v) (f : w.adicCompletion E → v.adicCompletion E),
      Continuous f → (∀ k : E, f (algebraMap E _ k) = algebraMap E _ k) → f (pLoc E w x) = pLoc E v x := by
    rintro _ v rfl f hf h
    exact congrFun ((HeightOneSpectrum.denseRange_algebraMap (K := E) v).equalizer hf continuous_id (funext h)) _
  refine FiniteAdeleRing.ext _ fun v => key v _ (conjSrc_conjSrc v) (conjLoc _ v ∘ conjLoc _ _)
    ((conjLoc_spec _ _).1.comp (conjLoc_spec _ _).1) fun k => ?_
  rw [Function.comp_apply, (conjLoc_spec _ _).2.1, (conjLoc_spec _ _).2.1]
  exact congrArg _ (IsCMField.complexConj_apply_apply E k)
theorem conjAd_conjAd (x : Ad E) : conjAd E (conjAd E x) = x :=
  ad_ext (by rw [pInf_conjAd, pInf_conjAd, starRingEnd_self_apply]) (cFin_cFin _)
theorem continuous_conjAd : Continuous (conjAd E) := by
  have h : Continuous (infEq E).symm := continuous_pi fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).continuous.comp
      (continuous_apply w)
  exact ((continuous_infEq E).comp (continuous_star.comp h)).prodMap (continuous_conjFin _)
variable (E a) in

def thetaA : GA E a →* GA E a := thetaGL a (conjAd E)
theorem thetaA_thetaA (g : GA E a) : thetaA E a (thetaA E a g) = g := thetaGL_thetaGL _ conjAd_conjAd g
theorem thetaA_infGL (y : GL (Fin a) (Cinf E)) :
    thetaA E a (infGL E a y) = infGL E a (thetaGL a (starRingEnd (Cinf E)) y) :=
  ga_ext (by rw [thetaA, map_thetaGL _ _ _ pInf_conjAd, pInf_infGL, pInf_infGL])
    (by rw [thetaA, map_thetaGL _ _ _ pFin_conjAd, pFin_infGL, pFin_infGL, map_one])
theorem thetaA_finGL (k : GL (Fin a) (Af E)) : thetaA E a (finGL E a k) = finGL E a (thetaGL a (cFin E) k) :=
  ga_ext (by rw [thetaA, map_thetaGL _ _ _ pInf_conjAd, pInf_finGL, pInf_finGL, map_one])
    (by rw [thetaA, map_thetaGL _ _ _ pFin_conjAd, pFin_finGL, pFin_finGL])
theorem thetaA_ratGL (γ : GL (Fin a) E) :
    thetaA E a (ratGL E a γ) = ratGL E a (thetaGL a (IsCMField.complexConj E).toRingEquiv.toRingHom γ) :=
  (map_thetaGL _ _ _ (fun x => (conjAd_algebraMap x).symm) γ).symm
theorem chart_theta (φ : GA E a → ℂ) (g : GA E a) {x : Lie E a} (hx : x ∈ invSet E a) :
    chart (fun g => φ (thetaA E a g)) g x = chart φ (thetaA E a g) (adjL (invL x)) ∧ adjL (invL x) ∈ invSet E a := by
  obtain ⟨u, hu⟩ := id hx
  obtain rfl : x = toL u.val := hu.symm
  rw [← toL_thetaGL, chart_val, chart_val, map_mul, thetaA_infGL]
  exact ⟨rfl, val_mem_invSet _⟩
theorem theta_mem_Sm {φ : GA E a → ℂ} (hφ : φ ∈ Sm E a) : (fun g => φ (thetaA E a g)) ∈ Sm E a := fun g =>
  ((hφ (thetaA E a g)).comp (fun x hx => (adjL.contDiff.contDiffAt.comp x (invL_smooth.1 x hx)).contDiffWithinAt)
    fun _ hx => (chart_theta φ g hx).2).congr fun _ hx => (chart_theta φ g hx).1
variable (E a) in

def pull : Sm E a ≃ₗ[ℂ] Sm E a where
  toFun φ := ⟨fun g => φ.1 (thetaA E a g), theta_mem_Sm φ.2⟩
  invFun φ := ⟨fun g => φ.1 (thetaA E a g), theta_mem_Sm φ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| funext fun g => congrArg φ.1 (thetaA_thetaA g)
  right_inv φ := Subtype.ext <| funext fun g => congrArg φ.1 (thetaA_thetaA g)
@[simp] theorem pull_apply (φ : Sm E a) (g : GA E a) : (pull E a φ).1 g = φ.1 (thetaA E a g) := rfl
@[simp] theorem pull_pull (φ : Sm E a) : pull E a (pull E a φ) = φ := (pull E a).left_inv φ
theorem rt_pull (h : GA E a) (φ : Sm E a) : rt E a h (pull E a φ) = pull E a (rt E a (thetaA E a h) φ) :=
  Subtype.ext <| funext fun g => congrArg φ.1 (map_mul (thetaA E a) g h)
theorem lie_pull (X : Lie E a) (φ : Sm E a) : lie E a X (pull E a φ) = pull E a (lie E a (-adjL X) φ) := by
  refine Subtype.ext <| funext fun g => ?_
  have e : chart (pull E a φ).1 g =ᶠ[𝓝 (oneL E a)] chart φ.1 (thetaA E a g) ∘ adjL ∘ invL :=
    Filter.eventually_of_mem (isOpen_invSet.mem_nhds isUnit_one) fun x hx => (chart_theta φ.1 g hx).1
  have h1 : (adjL ∘ invL) (oneL E a) = oneL E a :=
    (toL_thetaGL 1).symm.trans (by rw [map_one]; rfl)
  have h2 := HasFDerivAt.comp (oneL E a) (f := adjL ∘ invL)
    (by rw [h1]; exact (differentiableAt_chart φ.2 (thetaA E a g)).hasFDerivAt)
    (adjL.hasFDerivAt.comp (oneL E a) invL_smooth.2)
  change fderiv ℝ _ _ X = fderiv ℝ _ _ _
  rw [e.fderiv_eq, h2.fderiv]
  simp
theorem act_pull (o : Op E a) (φ : Sm E a) : act o (pull E a φ) = pull E a (act (thetaOp o) φ) := by
  cases o with
  | fin k => exact (rt_pull _ φ).trans (by rw [thetaA_finGL]; rfl)
  | cpt k => exact (rt_pull (infGL E a (Unitary.toUnits k)) φ).trans (by rw [thetaA_infGL, ← toUnits_conj_PhiK]; rfl)
  | lie X => exact lie_pull X φ
theorem pull_act (o : Op E a) (φ : Sm E a) : pull E a (act o φ) = act (thetaOp o) (pull E a φ) := by
  conv_lhs => rw [← pull_pull φ, act_pull, pull_pull]
def thetaChar (χ : HChar E) : HChar E :=
  ⟨(χ.1.comp (Units.map (conjAd E).toMonoidHom))⁻¹, (χ.2.1.comp (Continuous.units_map _ continuous_conjAd)).inv, fun k => by
    have h := χ.2.2 (Units.map (IsCMField.complexConj E).toRingEquiv.toMonoidHom k)
    rw [MonoidHom.inv_apply, inv_eq_one, ← h]
    exact congrArg χ.1 (Units.ext (conjAd_algebraMap (k : E)))⟩
theorem pull_Eop (τ : E →+* ℂ) (i j : Fin a) :
    ((pull E a).toLinearMap * rt E a (infGL E a (PhiU a (Cinf E)))) * (-Eop (ComplexEmbedding.conjugate τ) j i) =
      Eop τ i j * ((pull E a).toLinearMap * rt E a (infGL E a (PhiU a (Cinf E)))) := by
  set R := (pull E a).toLinearMap * rt E a (infGL E a (PhiU a (Cinf E))) with hR
  have h1 : ∀ X : Matrix (Fin a) (Fin a) (Cinf E), lie E a (toL X) * R = -(R * lie E a (toL Xᴴ)) := fun X => by
    rw [hR, mul_assoc, GlobalTheory.CapAdInv.rt_lie]
    refine LinearMap.ext fun φ => (lie_pull (toL X) _).trans ?_
    rw [map_neg, LinearMap.neg_apply, map_neg]
    rfl
  have h2 : ∀ z, lieS E a i j (atEmb τ z) * R = -(R * lieS E a j i (atEmb (ComplexEmbedding.conjugate τ) z)) := fun z => by
    have e : star (atEmb τ z) = atEmb (ComplexEmbedding.conjugate τ) z := by
      classical
      rw [atEmb_conj]
      unfold atEmb
      rw [Pi.star_single]
      split_ifs <;> rfl
    rw [lieS_apply, h1, Matrix.conjTranspose_single, e, lieS_apply]
  simp only [Eop, smul_mul_assoc, sub_mul, h2, mul_neg, mul_smul_comm, mul_sub]
  module
theorem cap_pull (τ : E →+* ℂ) (u : ℂ) (φ : Sm E a) :
    cap τ u (pull E a φ) = pull E a (((-1 : ℂ) ^ a • cap (a := a) (ComplexEmbedding.conjugate τ) (-u) : Module.End ℂ (Sm E a)) φ) := by
  have h := GlobalTheory.CapAdInv.qdet_semiconj (fun i j => -Eop (ComplexEmbedding.conjugate τ) j i) (Eop τ) _
    (pull_Eop (a := a) τ) (u + ((a : ℂ) - 1) / 2)
  have e : (a : ℂ) - 1 - (u + ((a : ℂ) - 1) / 2) = -u + ((a : ℂ) - 1) / 2 := by ring
  rw [(GlobalTheory.CapelliNegT.glRel_negT_and_qdet _ a _ (glRel_Eop (ComplexEmbedding.conjugate τ))).2, e, ← cap, ← cap] at h
  have h2 := (GlobalTheory.CapAdInv.cap_commute_rt_infGL E a (ComplexEmbedding.conjugate τ) (-u) (PhiU a (Cinf E))).smul_left
    ((-1 : ℂ) ^ a)
  generalize (-1 : ℂ) ^ a • cap (a := a) (ComplexEmbedding.conjugate τ) (-u) = z at h h2 ⊢
  generalize cap (a := a) τ u = z' at h ⊢
  obtain ⟨ψ, rfl⟩ : ∃ ψ, rt E a (infGL E a (PhiU a (Cinf E))) ψ = φ :=
    ⟨rt E a (infGL E a (PhiU a (Cinf E)))⁻¹ φ, Subtype.ext (funext fun g => congrArg φ.1 (mul_inv_cancel_right g _))⟩
  exact (LinearMap.congr_fun h ψ).symm.trans (congrArg (pull E a) (LinearMap.congr_fun h2.eq ψ).symm)
theorem Zalg_pull {z : Module.End ℂ (Sm E a)} (hz : z ∈ Zalg E a) :
    ∃ z' ∈ Zalg E a, ∀ φ, z (pull E a φ) = pull E a (z' φ) := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨τ, u, rfl⟩ := hx
    exact ⟨_, Subalgebra.smul_mem _ (Algebra.subset_adjoin (by exact ⟨_, _, rfl⟩)) _, cap_pull τ u⟩
  | algebraMap c => exact ⟨_, Subalgebra.algebraMap_mem _ c, fun φ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', h1, h2⟩ := hx
    obtain ⟨y', h3, h4⟩ := hy
    exact ⟨x' + y', add_mem h1 h3, fun φ => by simp [h2, h4]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', h1, h2⟩ := hx
    obtain ⟨y', h3, h4⟩ := hy
    exact ⟨x' * y', mul_mem h1 h3, fun φ => by simp [h2, h4]⟩
omit [IsCMField E] in

theorem height_theta (y : GL (Fin a) (Cinf E)) : height (thetaGL a (starRingEnd (Cinf E)) y) = height y := by
  have h1 : ∀ y : GL (Fin a) (Cinf E), ‖toL (thetaGL a (starRingEnd (Cinf E)) y).val‖ ≤ ‖toL (y⁻¹).val‖ := fun y =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
      change ‖(thetaGL a (starRingEnd (Cinf E)) y).val i j‖ ≤ _
      have e : ‖(thetaGL a (starRingEnd (Cinf E)) y).val i j‖ = ‖toL (y⁻¹).val j.rev i.rev‖ := by
        rw [thetaGL_apply]
        rcases neg_one_pow_eq_or (Cinf E) ((i : ℕ) + j) with h | h
        · rw [h, one_mul]; exact norm_star _
        · rw [h, neg_one_mul, norm_neg]; exact norm_star _
      exact e.trans_le ((norm_le_pi_norm _ _).trans (norm_le_pi_norm (toL (y⁻¹).val) _))
  have h2 : ∀ y : GL (Fin a) (Cinf E), height (thetaGL a (starRingEnd (Cinf E)) y) ≤ height y := fun y => by
    have h3 := h1 y⁻¹
    rw [inv_inv, map_inv] at h3
    unfold height
    linarith [h1 y]
  refine le_antisymm (h2 y) ?_
  conv_lhs => rw [← thetaGL_thetaGL _ starRingEnd_self_apply y]
  exact h2 _
theorem level_pull {φ : Sm E a} (h : IsOpen {k | finRep E a k φ = φ}) :
    IsOpen {k | finRep E a k (pull E a φ) = pull E a φ} := by
  convert h.preimage (continuous_thetaGL (cFin E) (continuous_conjFin _)) using 1
  ext k
  exact (Eq.congr_left (act_pull (.fin k) φ)).trans (pull E a).injective.eq_iff
theorem kfin_pull {φ : Sm E a} (h : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => cptRep E a k φ))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => cptRep E a k (pull E a φ))) := by
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range fun k => cptRep E a k φ)).map
    (pull E a).toLinearMap) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨_, rfl⟩, (act_pull (.cpt k) φ).symm⟩
theorem isAutForm_pull {φ : Sm E a} (h : IsAutForm φ) : IsAutForm (pull E a φ) where
  left γ g := by rw [pull_apply, map_mul, thetaA_ratGL, h.left, pull_apply]
  level := level_pull h.level
  kfin := kfin_pull h.kfin
  zfin := by
    have := h.zfin
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun z : Module.End ℂ (Sm E a) => z φ) ''
      Zalg E a)).map (pull E a).toLinearMap) (Submodule.span_le.2 ?_)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨z', h1, h2⟩ := Zalg_pull hz
    exact ⟨_, Submodule.subset_span ⟨z', h1, rfl⟩, (h2 φ).symm⟩
  growth g := by
    obtain ⟨C, N, h1⟩ := h.growth (thetaA E a g)
    refine ⟨C, N, fun y => ?_⟩
    rw [pull_apply, map_mul, thetaA_infGL, ← height_theta]
    exact h1 _
section Block
variable {R : Type} [CommRing R] {r s : ℕ}
def revIx (h : r + s = a) (p : BlockIx a s) : BlockIx a r :=
  ⟨(p.1.2.rev, p.1.1.rev), by have := p.2; have := p.1.2.2; simp only [Fin.val_rev]; omega⟩
def blockMap (h : r + s = a) (c : R →+* R) : (BlockIx a r → R) →+ (BlockIx a s → R) where
  toFun x p := (-1) ^ ((p.1.1 : ℕ) + p.1.2) * c (-x (revIx h p))
  map_zero' := funext fun p => by simp
  map_add' x y := funext fun p => by simp only [Pi.add_apply, neg_add, map_add, mul_add]
theorem thetaGL_unip (h : r + s = a) (c : R →+* R) (x : BlockIx a r → R) :
    thetaGL a c (unip x) = unip (blockMap h c x) := by
  ext i j
  rw [thetaGL_apply]
  change _ * c ((1 - nilM x : Matrix (Fin a) (Fin a) R) j.rev i.rev) =
    (1 + nilM (blockMap h c x) : Matrix (Fin a) (Fin a) R) i j
  have hi := i.2
  have hj := j.2
  simp only [Matrix.sub_apply, Matrix.add_apply, nilM, Matrix.of_apply, Matrix.one_apply, Fin.rev_inj]
  by_cases h1 : (i : ℕ) < s ∧ s ≤ (j : ℕ)
  · rw [dif_pos h1, dif_pos (by simp only [Fin.val_rev]; omega), if_neg (fun e => by subst e; omega),
      if_neg (fun e => by subst e; omega), zero_sub, zero_add]
    rfl
  · rw [dif_neg h1, dif_neg (by simp only [Fin.val_rev]; omega), sub_zero, add_zero]
    by_cases h2 : i = j
    · subst h2
      rw [if_pos rfl, map_one, mul_one, Even.neg_one_pow ⟨_, rfl⟩]
    · rw [if_neg h2, if_neg (Ne.symm h2), map_zero, mul_zero]
theorem blockMap_blockMap (h : r + s = a) (h' : s + r = a) (c : R →+* R) (hc : ∀ x, c (c x) = x) (x : BlockIx a r → R) :
    blockMap h' c (blockMap h c x) = x := by
  funext p
  have e : revIx h (revIx h' p) = p := Subtype.ext (Prod.ext (Fin.rev_rev _) (Fin.rev_rev _))
  change _ * c (-((-1) ^ ((p.1.2.rev : ℕ) + p.1.1.rev) * c (-x (revIx h (revIx h' p))))) = _
  rw [e, map_neg, map_mul, hc, map_pow, map_neg, map_one, mul_neg, ← mul_assoc, sign_rev, one_mul, neg_neg]
theorem continuous_blockMap [TopologicalSpace R] [IsTopologicalRing R] (h : r + s = a) (c : R →+* R) (hc : Continuous c) :
    Continuous (blockMap h c) :=
  continuous_pi fun p => continuous_const.mul (hc.comp (continuous_apply (revIx h p)).neg)
theorem blockMap_mem_ratN (h : r + s = a) {x : BlockIx a r → Ad E} (hx : x ∈ ratN E a r) :
    blockMap h (conjAd E) x ∈ ratN E a s := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨blockMap h (IsCMField.complexConj E).toRingEquiv.toRingHom y, funext fun p => ?_⟩
  change algebraMap E (Ad E) (_ * IsCMField.complexConj E _) = _ * conjAd E (-algebraMap E (Ad E) _)
  rw [map_mul, ← conjAd_algebraMap, map_neg, map_pow, map_neg, map_one]
end Block
open MeasureTheory in

theorem isCuspidal_pull {φ : GA E a → ℂ} (hφ : IsCuspidal φ) : IsCuspidal fun g => φ (thetaA E a g) := by
  intro r h0 h1 _ _ μ 𝓕 hμ hF g
  obtain ⟨s, h⟩ : ∃ s, r + s = a := ⟨a - r, by omega⟩
  have h' : s + r = a := by omega
  let β : (BlockIx a r → Ad E) ≃ₜ+ (BlockIx a s → Ad E) :=
    { toFun := blockMap h (conjAd E)
      invFun := blockMap h' (conjAd E)
      left_inv := blockMap_blockMap h h' _ conjAd_conjAd
      right_inv := blockMap_blockMap h' h _ conjAd_conjAd
      map_add' := map_add _
      continuous_toFun := continuous_blockMap h _ continuous_conjAd
      continuous_invFun := continuous_blockMap h' _ continuous_conjAd }
  let e : ratN E a s ≃ ratN E a r :=
    { toFun := fun y => ⟨β.symm y, blockMap_mem_ratN h' y.2⟩
      invFun := fun x => ⟨β x, blockMap_mem_ratN h x.2⟩
      left_inv := fun y => Subtype.ext (β.apply_symm_apply y)
      right_inv := fun x => Subtype.ext (β.symm_apply_apply x) }
  borelize (BlockIx a s → Ad E)
  let m := β.toHomeomorph.toMeasurableEquiv
  have h2 := hφ s (by omega) (by omega) (μ.map m) (m '' 𝓕) (β.isAddHaarMeasure_map μ)
    (hF.image_of_equiv m.toEquiv (MeasurePreserving.symm m ⟨m.measurable, rfl⟩).quasiMeasurePreserving e fun y x => by
      change β (β.symm y + x) = y + β x
      rw [map_add, β.apply_symm_apply]) (thetaA E a g)
  rw [m.measurableEmbedding.setIntegral_map, m.injective.preimage_image] at h2
  rw [← h2]
  congr 1
  funext x
  beta_reduce
  rw [map_mul, thetaA, thetaGL_unip h]
  rfl
def thetaSub (π : CuspSub E a) : CuspSub E a where
  V := π.V.map (pull E a).toLinearMap
  cusp := by rintro _ ⟨φ, hφ, rfl⟩; exact ⟨isAutForm_pull (π.cusp φ hφ).1, isCuspidal_pull (π.cusp φ hφ).2⟩
  stable := by
    rintro o _ ⟨φ, hφ, rfl⟩
    exact ⟨_, π.stable _ φ hφ, (act_pull o φ).symm⟩
  ne_bot h := π.ne_bot ((Submodule.map_eq_bot_iff (e := pull E a)).1 h)
  irred W hW hs := by
    have h := π.irred (W.comap (pull E a).toLinearMap) (fun φ hφ => by
      obtain ⟨ψ, h1, h2⟩ := hW hφ
      rwa [← (pull E a).injective h2]) fun o φ hφ => by
      change pull E a (act o φ) ∈ W
      rw [pull_act]
      exact hs _ _ hφ
    have e := Submodule.map_comap_eq_of_surjective (f := (pull E a).toLinearMap) (pull E a).surjective W
    exact h.imp (fun h => by rw [← e, h, Submodule.map_bot]) fun h => by rw [← e, h]
section Levi
variable {R : Type} [CommRing R] {d N : ℕ}
end Levi
end GlobalTheory.ThetaPull
end


