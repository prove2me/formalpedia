-- Prove2me | Definitions.hex_ef.hex_68.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealPointsToUnitaryGroupVal
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealPointsToUnitaryGroupVal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:47:58.050202+00:00
-- url     : https://prove2.me/theorems/ef681c86-eb84-5bc7-ae0f-8f0f81c4e4fe
-- title:
--   Real Points To Unitary Group Val
-- statement:
--   Definitions and structural lemmas for Real Points To Unitary Group Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/RealPointsToUnitaryGroupVal.lean

import Mathlib
import Definitions.hex_c6.hex_60.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FinrankPartTrivialMulRel
import Definitions.hex_d5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankGroupCohomologyFunRep
import Definitions.hex_82.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianCongrOfPositiveIndexEq
import Definitions.hex_f9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRealTensorToProdMatrixAlgebrasInfPlaces
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JmMulJm
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1c.hex_21.Thm_Formalism_UG_P_sign_neg
import Theorems.hex_35.hex_6e.Thm_Formalism_UG_P_sign_pos
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_f0.hex_d4.Thm_GlobalTheory_AutFunCounterexample_gram_herm
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_97.hex_41.Thm_GlobalTheory_HermCongruence_exists_congr_signVec
import Theorems.hex_9c.hex_61.Thm_GlobalTheory_HkPart_Intertw_comp
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ac.hex_81.Thm_GlobalTheory_LKTrip_HTGroup_psiR_tmul
import Theorems.hex_5a.hex_6d.Thm_GlobalTheory_LKTrip_mul_eq_smul_one_comm
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_4c.hex_3d.Thm_GroundTheory_ProfCoh_groupCohomologyPiEquiv_apply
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
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.ProfCoh.groupCohomologyPiEquiv_apply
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
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open NumberField Matrix GlobalTheory.LKTrip GlobalTheory.Mt.Adelic ReciprocityTheory.ChartRestriction.DS GlobalTheory.Kg
open scoped TensorProduct Matrix.Norms.L2Operator
namespace GlobalTheory.HTBetti
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)
abbrev Gf : Type := G.GAf × G.GQp
def toF : G.GQ →* Gf G := G.toAf.prod (ubc ℚ_[p])
def level (L : G.Level) (Kp : Subgroup G.GQp) : Subgroup (Gf G) := (L.K : Subgroup G.GAf).prod Kp
abbrev coh (Kf : Subgroup (Gf G)) {d : ℕ} (ξ₀ : G.GQ →* Matrix (Fin d) (Fin d) ℂ) (q : ℕ) : Type :=
  groupCohomology (Rep.of (funRepY (toF G) Kf ξ₀)) q
def hecke {Kf : Subgroup (Gf G)} {n : ℕ} {z : Fin n → Gf G} (hz : IsHeckeFam Kf z) {d : ℕ}
    (ξ₀ : G.GQ →* Matrix (Fin d) (Fin d) ℂ) (q : ℕ) : Module.End ℂ (coh G Kf ξ₀ q) :=
  heckeCoh (ρf := toF G) hz ξ₀ q
def heckeRel (Kf : Subgroup (Gf G)) {d : ℕ} (ξ₀ : G.GQ →* Matrix (Fin d) (Fin d) ℂ) (q : ℕ) :
    GlobalTheory.HkPart.HeckeRel ℂ Kf (coh G Kf ξ₀ q) :=
  GlobalTheory.HkPart.HeckeRel.ofFun fun z hz => hecke G hz ξ₀ q
abbrev piPart {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (Gf G) V) (Kf : Subgroup (Gf G))
    {d : ℕ} (ξ₀ : G.GQ →* Matrix (Fin d) (Fin d) ℂ) (q : ℕ) :
    Submodule ℂ (GlobalTheory.HkPart.fix π Kf →ₗ[ℂ] coh G Kf ξ₀ q) :=
  GlobalTheory.HkPart.part π Kf (heckeRel G Kf ξ₀ q)
section Classes
variable (Kf : Subgroup (Gf G))
abbrev act : MulAction G.GQ (Gf G ⧸ Kf) := yAct (toF G) Kf
abbrev Classes : Type := letI := act G Kf; MulAction.orbitRel.Quotient G.GQ (Gf G ⧸ Kf)
def pt (c : Classes G Kf) : Gf G ⧸ Kf := letI := act G Kf; Quotient.out c
def gam (y : Gf G ⧸ Kf) : Subgroup G.GQ := letI := act G Kf; MulAction.stabilizer G.GQ y
theorem pt_cover : letI := act G Kf; ∀ y : Gf G ⧸ Kf, ∃ c : Classes G Kf, ∃ g : G.GQ, g • pt G Kf c = y := by
  letI := act G Kf
  intro y
  refine ⟨Quotient.mk'' y, ?_⟩
  have h : pt G Kf (Quotient.mk'' y) ∈ MulAction.orbit G.GQ y :=
    MulAction.orbitRel_apply.1 (Quotient.exact (Quotient.out_eq (Quotient.mk'' y : Classes G Kf)))
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 h
  exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
theorem pt_disjoint : letI := act G Kf;
    ∀ (i j : Classes G Kf) (g : G.GQ), g • pt G Kf i = pt G Kf j → i = j := by
  letI := act G Kf
  intro i j g h
  rw [← Quotient.out_eq i, ← Quotient.out_eq j]
  apply Quotient.sound
  refine MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g⁻¹, ?_⟩)
  change g⁻¹ • pt G Kf j = pt G Kf i
  rw [← h, inv_smul_smul]
def cohEquivPi {d : ℕ} (ξ₀ : G.GQ →* Matrix (Fin d) (Fin d) ℂ) (q : ℕ) :
    coh G Kf ξ₀ q ≃ₗ[ℂ] ∀ c : Classes G Kf,
      groupCohomology (Rep.of (GlobalTheory.BorelCoh.matVecRep (ξ₀.comp (gam G Kf (pt G Kf c)).subtype))) q :=
  letI := act G Kf
  GlobalTheory.BorelCoh.Shapiro.cohEquiv ξ₀ (pt G Kf) (pt_cover G Kf) (pt_disjoint G Kf) q
end Classes
section UJpm
variable {T : Type} [Fintype T] {n : ℕ}
def UJpm (ε : T → Fin n → Bool) : Subgroup (MatT T n)ˣ where
  carrier := {g | ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ τ, (g.val τ)ᴴ * Jm (ε τ) * g.val τ = (s : ℂ) • Jm (ε τ)}
  one_mem' := ⟨1, Or.inl rfl, fun τ => by simp⟩
  mul_mem' := by
    rintro g h ⟨s, hs, hg⟩ ⟨t, ht, hh⟩
    refine ⟨s * t, ?_, fun τ => ?_⟩
    · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
    · simp only [Units.val_mul, Pi.mul_apply, Matrix.conjTranspose_mul]
      calc (h.val τ)ᴴ * (g.val τ)ᴴ * Jm (ε τ) * (g.val τ * h.val τ)
          = (h.val τ)ᴴ * ((g.val τ)ᴴ * Jm (ε τ) * g.val τ) * h.val τ := by simp only [Matrix.mul_assoc]
        _ = ((s * t : ℝ) : ℂ) • Jm (ε τ) := by
          rw [hg τ, Matrix.mul_smul, Matrix.smul_mul, hh τ, smul_smul]
          push_cast; ring_nf
  inv_mem' := by
    rintro g ⟨s, hs, hg⟩
    refine ⟨s, hs, fun τ => ?_⟩
    have h1 : g.val τ * (g⁻¹).val τ = 1 := by
      rw [← Pi.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Pi.one_apply]
    have hss : (s : ℂ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    calc ((g⁻¹).val τ)ᴴ * Jm (ε τ) * (g⁻¹).val τ
        = (s : ℂ) • (((g⁻¹).val τ)ᴴ * ((s : ℂ) • Jm (ε τ)) * (g⁻¹).val τ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hss, one_smul]
      _ = (s : ℂ) • ((g.val τ * (g⁻¹).val τ)ᴴ * Jm (ε τ) * (g.val τ * (g⁻¹).val τ)) := by
          rw [← hg τ]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (s : ℂ) • Jm (ε τ) := by rw [h1]; simp
end UJpm
section Frame
def eps (v : InfinitePlace G.F) : Fin G.n → Bool := fun i => decide (0 < (G.gram_herm v).eigenvalues i)
theorem Jm_eps (v : InfinitePlace G.F) :
    Jm (eps G v) = diagonal (GlobalTheory.HermCongruence.signVec (G.gram_herm v)) := by
  unfold Jm eps GlobalTheory.HermCongruence.signVec
  congr 1
  funext i
  by_cases h : 0 < (G.gram_herm v).eigenvalues i <;> simp [h]
def frame (v : InfinitePlace G.F) : GL (Fin G.n) ℂ :=
  (GlobalTheory.HermCongruence.exists_congr_signVec (G.gram_herm v) (G.gram_det v)).choose
theorem frame_spec (v : InfinitePlace G.F) :
    ((frame G v : Matrix (Fin G.n) (Fin G.n) ℂ))ᴴ * G.gram v * (frame G v : Matrix (Fin G.n) (Fin G.n) ℂ) =
      Jm (eps G v) := by
  rw [Jm_eps]
  exact (GlobalTheory.HermCongruence.exists_congr_signVec (G.gram_herm v) (G.gram_det v)).choose_spec
def conjGL {m : ℕ} (P : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ →ₐ[ℝ] Matrix (Fin m) (Fin m) ℂ where
  toFun X := ((P⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) * X * P
  map_one' := by
    rw [Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  map_mul' X Y := by
    have h : ((P : Matrix (Fin m) (Fin m) ℂ) * ((P⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    show ((P⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) * (X * Y) * P =
      ((P⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) * X * P * (((P⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) * Y * P)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P : Matrix (Fin m) (Fin m) ℂ), h, Matrix.one_mul]
  map_zero' := by simp
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    show ((P⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) * algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) r * P = _
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Units.val_mul,
      inv_mul_cancel, Units.val_one]
theorem conjGL_apply {m : ℕ} (P : GL (Fin m) ℂ) (X : Matrix (Fin m) (Fin m) ℂ) :
    conjGL P X = ((P⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) * X * P := rfl
theorem conjGL_sim {m : ℕ} (P : GL (Fin m) ℂ) (h X : Matrix (Fin m) (Fin m) ℂ) (c : ℂ)
    (hX : Xᴴ * h * X = c • h) :
    (conjGL P X)ᴴ * ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * h * P) * conjGL P X =
      c • ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * h * P) := by
  have h1 : (((P⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ))ᴴ * (P : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.conjTranspose_one]
  have h2 : (P : Matrix (Fin m) (Fin m) ℂ) * ((P⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [conjGL_apply]
  calc _ = (P : Matrix (Fin m) (Fin m) ℂ)ᴴ * Xᴴ *
        ((((P⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ))ᴴ * (P : Matrix (Fin m) (Fin m) ℂ)ᴴ) * h *
        ((P : Matrix (Fin m) (Fin m) ℂ) * ((P⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)) * X * P := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (P : Matrix (Fin m) (Fin m) ℂ)ᴴ * (Xᴴ * h * X) * P := by
        rw [h1, h2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [hX, Matrix.mul_smul, Matrix.smul_mul]
def mat : ℝ ⊗[ℚ] G.C →ₐ[ℝ] MatT (InfinitePlace G.F) G.n :=
  Pi.algHom ℝ _ fun v => (conjGL (frame G v)).comp (G.psiR v)
theorem mat_apply (x : ℝ ⊗[ℚ] G.C) (v : InfinitePlace G.F) : mat G x v = conjGL (frame G v) (G.psiR v x) := rfl
theorem psiR_star (v : InfinitePlace G.F) (x : ℝ ⊗[ℚ] G.C) :
    G.psiR v (starT G.star ℝ x).unop = (G.gram v)⁻¹ * (G.psiR v x)ᴴ * G.gram v := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r c =>
    rw [starT_tmul, HTGroup.psiR_tmul, HTGroup.psiR_tmul, G.psi_star, Matrix.conjTranspose_smul, star_trivial,
      Matrix.mul_smul, Matrix.smul_mul]
  | add x y hx hy =>
    simp only [map_add, MulOpposite.unop_add, hx, hy, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
theorem psiR_sim (g : G.GR) (v : InfinitePlace G.F) :
    (G.psiR v ((g : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).1 : ℝ ⊗[ℚ] G.C))ᴴ * G.gram v *
        G.psiR v ((g : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).1 : ℝ ⊗[ℚ] G.C) =
      ((((g : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).2 : ℝˣ) : ℝ) : ℂ) • G.gram v := by
  set x : ℝ ⊗[ℚ] G.C := ((g : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).1 : ℝ ⊗[ℚ] G.C)
  set c : ℝ := (((g : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).2 : ℝˣ) : ℝ)
  have hx : x * (starT G.star ℝ x).unop = algebraMap ℝ (ℝ ⊗[ℚ] G.C) c := g.2
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Units.ne_zero _)
  have hdet : IsUnit (G.gram v).det := (G.gram_det v).isUnit
  have h1 := congrArg (G.psiR v) hx
  rw [map_mul, psiR_star, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    RCLike.real_smul_eq_coe_smul (K := ℂ)] at h1
  have h2 : (G.gram v)⁻¹ * (G.psiR v x)ᴴ * G.gram v * G.psiR v x = (c : ℂ) • 1 :=
    (mul_eq_smul_one_comm hc).1 h1
  calc (G.psiR v x)ᴴ * G.gram v * G.psiR v x
      = G.gram v * ((G.gram v)⁻¹ * (G.psiR v x)ᴴ * G.gram v * G.psiR v x) := by
        simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    _ = _ := by rw [h2, Matrix.mul_smul, Matrix.mul_one]
end Frame
section Norm
def invSqrtAbs : ℝˣ →* ℝˣ where
  toFun c := Units.mk0 (Real.sqrt |(c : ℝ)|)⁻¹ (inv_ne_zero (Real.sqrt_pos.2 (abs_pos.2 c.ne_zero)).ne')
  map_one' := by ext; simp
  map_mul' a b := by
    ext
    simp [abs_mul, Real.sqrt_mul (abs_nonneg _), mul_inv, mul_comm]
theorem invSqrtAbs_sq (c : ℝˣ) : ((invSqrtAbs c : ℝˣ) : ℝ) * (invSqrtAbs c : ℝˣ) * c = SignType.sign (c : ℝ) := by
  have hc := c.ne_zero
  have hpos : 0 < |(c : ℝ)| := abs_pos.2 hc
  show (Real.sqrt |(c : ℝ)|)⁻¹ * (Real.sqrt |(c : ℝ)|)⁻¹ * c = _
  rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  rcases lt_or_gt_of_ne hc with h | h
  · rw [abs_of_neg h, sign_neg h]; field_simp; simp
  · rw [abs_of_pos h, sign_pos h]; field_simp; simp
def normR : G.GR →* (ℝ ⊗[ℚ] G.C)ˣ where
  toFun g := Units.map (algebraMap ℝ (ℝ ⊗[ℚ] G.C) : ℝ →* ℝ ⊗[ℚ] G.C) (invSqrtAbs (uSimR ℝ g)) *
    (g : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).1
  map_one' := by simp
  map_mul' g h := by
    ext
    simp only [map_mul, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, Subgroup.coe_mul, Prod.fst_mul]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, Algebra.commutes]
theorem normR_val (g : G.GR) : ((normR G g : (ℝ ⊗[ℚ] G.C)ˣ) : ℝ ⊗[ℚ] G.C) =
    algebraMap ℝ (ℝ ⊗[ℚ] G.C) ((invSqrtAbs (uSimR ℝ g) : ℝˣ) : ℝ) * ((g : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).1 : ℝ ⊗[ℚ] G.C) := rfl
theorem mat_normR_sim (g : G.GR) (v : InfinitePlace G.F) :
    (mat G (normR G g : ℝ ⊗[ℚ] G.C) v)ᴴ * Jm (eps G v) * mat G (normR G g : ℝ ⊗[ℚ] G.C) v =
      (((SignType.sign (((g : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).2 : ℝˣ) : ℝ) : ℝ)) : ℂ) • Jm (eps G v) := by
  set t : ℝ := ((invSqrtAbs (uSimR ℝ g) : ℝˣ) : ℝ)
  set c : ℝˣ := (g : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).2
  have hY := conjGL_sim (frame G v) (G.gram v) _ _ (psiR_sim G g v)
  rw [frame_spec] at hY
  have hM : mat G (normR G g : ℝ ⊗[ℚ] G.C) v = (t : ℂ) • conjGL (frame G v)
      (G.psiR v ((g : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).1 : ℝ ⊗[ℚ] G.C)) := by
    rw [normR_val, map_mul, AlgHom.commutes, Pi.mul_apply, mat_apply]
    rw [Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hs' : t * t * (c : ℝ) = (SignType.sign (c : ℝ) : ℝ) := invSqrtAbs_sq (uSimR ℝ g)
  have hst : star (t : ℂ) = t := Complex.conj_ofReal t
  rw [hM, Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  rw [hY, smul_smul, smul_smul, hst]
  congr 1
  exact_mod_cast hs'
def realPointsToUnitaryGroup : G.GR →* UJpm (eps G) :=
  ((Units.map (mat G).toMonoidHom).comp (normR G)).codRestrict _ fun g =>
    ⟨SignType.sign (((g : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).2 : ℝˣ) : ℝ), by
      rcases lt_or_gt_of_ne (((g : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).2 : ℝˣ).ne_zero) with h | h
      · right; rw [sign_neg h]; rfl
      · left; rw [sign_pos h]; rfl,
     fun v => mat_normR_sim G g v⟩
def PosSim : Prop := ∀ g : G.GR, 0 < (((g : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).2 : ℝˣ) : ℝ)
def toUJ (h : PosSim G) : G.GR →* UJfam (eps G) :=
  ((Units.map (mat G).toMonoidHom).comp (normR G)).codRestrict _ fun g v => by
    have := mat_normR_sim G g v
    rw [sign_pos (h g)] at this
    simpa using this
def rho1 : G.GQ →* UJpm (eps G) := (realPointsToUnitaryGroup G).comp G.toR
def rhoI (h : PosSim G) : G.GQ →* UJfam (eps G) := (toUJ G h).comp G.toR
def gamR (h : PosSim G) (Kf : Subgroup (Gf G)) (y : Gf G ⧸ Kf) : Subgroup (UJfam (eps G)) :=
  (gam G Kf y).map (rhoI G h)
end Norm
def Aniso : Prop := ∀ x : G.C, (G.star x).unop * x = 0 → x = 0
theorem aniso_of_division (h : ∀ x : G.C, x ≠ 0 → IsUnit x) : Aniso G := by
  intro x hx
  by_contra hne
  obtain ⟨u, rfl⟩ := h x hne
  have h0 : (G.star (u : G.C)).unop = 0 := by
    have := congrArg (· * ((u⁻¹ : G.Cˣ) : G.C)) hx
    simpa [mul_assoc] using this
  apply hne
  rw [← G.star_star (u : G.C), h0]
  simp
section Inhabitant
variable (Kf : Subgroup (Gf G))
abbrev xiTriv : G.GQ →* Matrix (Fin 1) (Fin 1) ℂ := 1
theorem const_mem_invariants :
    (fun _ _ => (1 : ℂ) : Gf G ⧸ Kf → Fin 1 → ℂ) ∈ (funRepY (toF G) Kf (xiTriv G)).invariants := by
  intro γ
  funext y i
  induction y using QuotientGroup.induction_on with
  | H x => rw [funRepY_apply]; simp
instance nontrivial_coh_zero : Nontrivial (coh G Kf (xiTriv G) 0) := by
  haveI : Nontrivial (funRepY (toF G) Kf (xiTriv G)).invariants :=
    ⟨⟨⟨_, const_mem_invariants G Kf⟩, 0, fun h => by
      have := congrFun (congrFun (congrArg Subtype.val h) (QuotientGroup.mk 1)) 0
      simp at this⟩⟩
  exact (groupCohomology.H0Iso _).toLinearEquiv.toEquiv.nontrivial
end Inhabitant
section Examples
open GlobalTheory.LKTrip.Example
example (v : InfinitePlace QI) : eps (ex 1 one_ne_zero) v ⟨0, Nat.one_pos⟩ = true := by
  unfold eps
  have h := eig_Hc 1 v.embedding ⟨0, Nat.one_pos⟩
  change decide (0 < (isHermitian_gramAt (herm_Hc 1) v.embedding).eigenvalues ⟨0, Nat.one_pos⟩) = true
  rw [h]; norm_num
example (v : InfinitePlace QI) : eps (ex (-1) (by norm_num)) v ⟨0, Nat.one_pos⟩ = false := by
  unfold eps
  have h := eig_Hc (-1) v.embedding ⟨0, Nat.one_pos⟩
  change decide (0 < (isHermitian_gramAt (herm_Hc (-1)) v.embedding).eigenvalues ⟨0, Nat.one_pos⟩) = false
  rw [h]; norm_num
example (c : ℚ) (hc : c ≠ 0) : Aniso (ex c hc) := by
  refine aniso_of_division _ fun x hx => ?_
  let y : Matrix (Fin 1) (Fin 1) QI := x
  have h : IsUnit y := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
    refine (Ne.isUnit fun h0 => hx ?_)
    show y = 0
    ext i j
    fin_cases i; fin_cases j
    exact h0
  exact h
example : Nontrivial (coh (ex 1 one_ne_zero) ⊤ (xiTriv _) 0) := inferInstance
example (Kf : Subgroup (Gf (ex 1 one_ne_zero))) :
    piPart (ex 1 one_ne_zero) (Representation.trivial ℂ _ ℂ) Kf (xiTriv _) 0 ≤ ⊤ := le_top
end Examples
end GlobalTheory.HTBetti


