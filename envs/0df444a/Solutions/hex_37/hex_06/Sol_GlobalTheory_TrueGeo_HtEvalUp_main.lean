-- Prove2me | solution 1 for GlobalTheory.TrueGeo.HtEvalUp.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:09:40.193974+00:00
-- url     : https://prove2.me/submissions/cc16e557-a7f9-4569-a782-2f339c9e84ce

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_dc.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtEqOfResidueFieldHom
import Definitions.hex_25.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumLogEmbeddingAddFinsumLogAdicAbvEqZero
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
import Definitions.hex_f8.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HtTrivAndNefIff
import Definitions.hex_1f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMetricGeneratedSectionsBound
import Theorems.hex_f8.hex_5c.Thm_GlobalTheory_TrueGeo_HtEvalUp_le_mul_finsum_cond
import Theorems.hex_ad.hex_de.Thm_GlobalTheory_TrueGeo_HtEvalUp_finsum_le_finsum_of_finite
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_82.hex_8f.Thm_GlobalTheory_Cartier_CartierDiv_isEqn_iff_generatesAt_inv
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_f8.hex_50.Thm_GlobalTheory_ProjVar_CxExt_lift_of
import Theorems.hex_a9.hex_97.Thm_GlobalTheory_ProjVar_CxExt_map_of
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_ProjVar_Var_Met_SmoothOn_mPow
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_5a.hex_6d.Thm_GlobalTheory_ProjVar_Var_pn_mPow
import Theorems.hex_99.hex_88.Thm_GlobalTheory_ProjVar_Var_pn_mul
import Theorems.hex_a7.hex_9c.Thm_GlobalTheory_ProjVar_Var_pn_nonneg
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_9c.hex_b2.Thm_GlobalTheory_TrueGeo_Base_isEqn_eqn
import Theorems.hex_7c.hex_10.Thm_GlobalTheory_TrueGeo_Base_valAt_zpow
import Theorems.hex_ad.hex_e5.Thm_GlobalTheory_TrueGeo_CxSt_pn_nonneg
import Theorems.hex_b2.hex_2c.Thm_GlobalTheory_TrueGeo_HtTwist_exists_card
import Theorems.hex_08.hex_5a.Thm_GlobalTheory_TrueGeo_TrivNef_finsum_neg_log
import Theorems.hex_b8.hex_c2.Thm_GlobalTheory_TrueGeo_TrivNef_ratVal_eq_valAt
import Theorems.hex_35.hex_94.Thm_GlobalTheory_TrueGeo_exists_finprod_valAt_eq
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_06.hex_b1.Thm_GlobalTheory_sum_log_embedding_add_finsum_log_adicAbv_eq_zero
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.ProjVar.CxExt.lift_of
attribute [local simp] GlobalTheory.ProjVar.CxExt.map_of
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.HtEvalUp
namespace GlobalTheory.TrueGeo.HtEvalUp
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (k : ℕ+) (x : Y.X),
    IsClosed ({x} : Set Y.X) →
    (∀ y : AlgPt Y, below y.1 = x → {v : HeightOneSpectrum (𝓞 F) | ∃ e : Ext v, A.lg v e y ≠ 0}.Finite) →
    ∀ s : Y.Fn, ((k : ℕ) • A.D).GeneratesAt x s →
    ∀ (α : (F →+* ℂ) → ℝ) (β : HeightOneSpectrum (𝓞 F) → ℝ), (Function.support β).Finite →
    (∀ (σ : F →+* ℂ) (z : Pts Y σ), under z = x →
      Real.exp (-(2 * α σ)) ≤ C.pn Y σ _ (C.mPow Y σ A.D (k : ℕ) (A.m σ)) (C.cx Y σ s) z) →
    (∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y), below y.1 = x →
      Real.exp (-β v) ≤ e.w (valAt y.1 (s * (eqn A.D x : Y.Fn) ^ (k : ℕ))) * Real.exp ((k : ℕ) * A.lg v e y)) →
    A.ht x ≤ (∑ σ : F →+* ℂ, (α σ + (k : ℕ) * (A.n : ℕ) * A.ci (InfinitePlace.mk σ)) + ∑ᶠ v, β v) /
      ((k : ℕ) * (A.n : ℕ) * (Module.finrank ℚ F : ℝ)) := by
  intro F _ _ C Y A k x hx hlg s hs α β hβ hα hβv
  classical
  have hE : A.D.IsEqn x (eqn A.D x) := Base.isEqn_eqn A.D x
  have hEk : ((k : ℕ) • A.D).IsEqn x (eqn A.D x ^ (k : ℕ)) := hE.nsmul _
  have hu : UnitAt x (s * (eqn A.D x : Y.Fn) ^ (k : ℕ)) := by
    have := hEk.generatesAt_iff.1 hs
    simpa [Units.val_pow_eq_pow_val] using this
  obtain ⟨d, hd0, hc⟩ := HtTwist.exists_card Y.str x hx
  obtain ⟨N, hN, H⟩ := exists_finprod_valAt_eq F Y x hx _ hu
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := Nat.cast_pos.2 k.pos

  have hArch (σ : F →+* ℂ) : (d : ℝ) * (-(α σ + (k : ℕ) * (A.n : ℕ) * A.ci (InfinitePlace.mk σ))) +
      -Real.log ‖σ N‖ ≤ ((k : ℕ) : ℝ) * ∑ᶠ (z : Pts Y σ) (_ : under z = x),
        (Real.log (C.pn Y σ A.D (A.m σ) (C.cx Y σ ((eqn A.D x)⁻¹ : Y.Fnˣ)) z) / 2 -
          (A.n : ℕ) * A.ci (InfinitePlace.mk σ)) := by
    obtain ⟨hf, hp⟩ := H ℂ σ
    have key := TrivNef.finsum_neg_log (normHom : ℂ →*₀ ℝ).toMonoidHom (fun a ha => norm_ne_zero_iff.2 ha) hf
      (fun y => valAt y.1 (s * (eqn A.D x : Y.Fn) ^ (k : ℕ))) fun y hy => (Base.valAt_zpow y.1 (hy ▸ hu)).1
    rw [hp] at key
    have key' : ∑ᶠ (z : Pts Y σ) (_ : under z = x), -Real.log ‖valAt z.1 (s * (eqn A.D x : Y.Fn) ^ (k : ℕ))‖ =
        -Real.log ‖σ N‖ := key
    rw [← key']
    refine le_mul_finsum_cond (hc ℂ σ) hd0 _ _ _ _ fun z hz => ?_
    have hz' : below z.1 = x := hz
    have hz2 : under z = x := hz
    have hGz : valAt z.1 (s * (eqn A.D x : Y.Fn) ^ (k : ℕ)) ≠ 0 := (Base.valAt_zpow z.1 (hz' ▸ hu)).1
    have hsplit : s = s * (eqn A.D x : Y.Fn) ^ (k : ℕ) * (((eqn A.D x)⁻¹ : Y.Fnˣ) : Y.Fn) ^ (k : ℕ) := by
      rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
    have hgen : A.D.GeneratesAt (under z) (((eqn A.D x)⁻¹ : Y.Fnˣ) : Y.Fn) := by
      rw [hz2, Units.val_inv_eq_inv_val]; exact CartierDiv.isEqn_iff_generatesAt_inv.1 hE
    have hreg : ((k : ℕ) • A.D).RegularAt (under z) ((((eqn A.D x)⁻¹ : Y.Fnˣ) : Y.Fn) ^ (k : ℕ)) := by
      rw [hz2]
      convert (CartierDiv.isEqn_iff_generatesAt_inv.1 hEk).regularAt using 1
      simp [Units.val_pow_eq_pow_val, inv_pow]
    have hGreg : RegAt (under z) (s * (eqn A.D x : Y.Fn) ^ (k : ℕ)) := by rw [hz2]; exact hu.regAt
    have hpn : C.pn Y σ _ (C.mPow Y σ A.D (k : ℕ) (A.m σ)) (C.cx Y σ s) z =
        ‖valAt z.1 (s * (eqn A.D x : Y.Fn) ^ (k : ℕ))‖ ^ 2 *
          C.pn Y σ A.D (A.m σ) (C.cx Y σ ((eqn A.D x)⁻¹ : Y.Fnˣ)) z ^ (k : ℕ) := by
      conv_lhs => rw [hsplit]
      rw [C.pn_mul Y σ _ _ _ _ z hGreg hreg, C.pn_mPow Y σ A.D (k : ℕ) (A.m σ) _ z hgen, TrivNef.ratVal_eq_valAt]
    have hh := hα σ z hz
    rw [hpn] at hh
    have hP0 := C.pn_nonneg Y σ A.D (A.m σ) (C.cx Y σ ((eqn A.D x)⁻¹ : Y.Fnˣ)) z
    have ha : 0 < ‖valAt z.1 (s * (eqn A.D x : Y.Fn) ^ (k : ℕ))‖ := norm_pos_iff.2 hGz
    have hP : 0 < C.pn Y σ A.D (A.m σ) (C.cx Y σ ((eqn A.D x)⁻¹ : Y.Fnˣ)) z := by
      rcases hP0.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h, zero_pow (PNat.ne_zero k), mul_zero] at hh
        exact absurd hh (not_le.2 (Real.exp_pos _))
    have hl := Real.log_le_log (Real.exp_pos _) hh
    rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
    simp only [Nat.cast_ofNat] at hl
    have e : ((k : ℕ) : ℝ) * (Real.log (C.pn Y σ A.D (A.m σ) (C.cx Y σ ((eqn A.D x)⁻¹ : Y.Fnˣ)) z) / 2 -
        (A.n : ℕ) * A.ci (InfinitePlace.mk σ)) = ((k : ℕ) : ℝ) * Real.log (C.pn Y σ A.D (A.m σ)
          (C.cx Y σ ((eqn A.D x)⁻¹ : Y.Fnˣ)) z) / 2 - (k : ℕ) * (A.n : ℕ) * A.ci (InfinitePlace.mk σ) := by ring
    rw [e]
    linarith

  have hA : Nat.card {y : AlgPt Y // below y.1 = x} = d := hc _ _
  have hFin (v : HeightOneSpectrum (𝓞 F)) : (d : ℝ) * (-β v) + -Real.log (NumberField.HeightOneSpectrum.adicAbv F v N) ≤
      ((k : ℕ) : ℝ) * ∑ᶠ (y : AlgPt Y) (_ : below y.1 = x), A.lg v (Ext.instNonempty v).some y := by
    obtain ⟨hf, hp⟩ := H (AlgebraicClosure F) (algebraMap F _)
    have key := TrivNef.finsum_neg_log (Ext.instNonempty v).some.w.toMonoidHom
      (fun a ha => (Ext.instNonempty v).some.w.ne_zero ha) hf
      (fun y => valAt y.1 (s * (eqn A.D x : Y.Fn) ^ (k : ℕ))) fun y hy => (Base.valAt_zpow y.1 (hy ▸ hu)).1
    rw [hp] at key
    have key' : ∑ᶠ (y : AlgPt Y) (_ : below y.1 = x),
        -Real.log ((Ext.instNonempty v).some.w (valAt y.1 (s * (eqn A.D x : Y.Fn) ^ (k : ℕ)))) =
        -Real.log (NumberField.HeightOneSpectrum.adicAbv F v N) :=
      key.trans (congrArg (fun a => -Real.log a) ((Ext.instNonempty v).some.w_alg N))
    rw [← key']
    refine le_mul_finsum_cond hA hd0 _ _ _ _ fun y hy => ?_
    have h1 := hβv v (Ext.instNonempty v).some y hy
    have hw : 0 < (Ext.instNonempty v).some.w (valAt y.1 (s * (eqn A.D x : Y.Fn) ^ (k : ℕ))) :=
      (Ext.instNonempty v).some.w.pos (Base.valAt_zpow y.1 (hy ▸ hu)).1
    have hl := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, Real.log_mul hw.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    linarith

  have hfin : Finite {y : AlgPt Y // below y.1 = x} := Nat.finite_of_card_ne_zero (hA ▸ hd0)
  have hS : (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      ∑ᶠ (y : AlgPt Y) (_ : below y.1 = x), A.lg v (Ext.instNonempty v).some y).Finite := by
    refine (Set.finite_iUnion fun y : {y : AlgPt Y // below y.1 = x} => hlg y.1 y.2).subset fun v hv => ?_
    by_contra hn
    apply hv
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    rw [finsum_eq_if]
    split_ifs with hy
    · by_contra h0
      exact hn (Set.mem_iUnion.2 ⟨⟨y, hy⟩, ⟨_, h0⟩⟩)
    · rfl
  obtain ⟨hPF1, hPF2⟩ := sum_log_embedding_add_finsum_log_adicAbv_eq_zero F N hN
  have hb1 : (Function.support fun v => (d : ℝ) * (-β v)).Finite := hβ.subset fun v hv h0 => hv (by simp [h0])
  have hb2 : (Function.support fun v => -Real.log (NumberField.HeightOneSpectrum.adicAbv F v N)).Finite :=
    hPF1.subset fun v hv h0 => hv (by simp [h0])
  have hb3 : (Function.support fun v => (d : ℝ) * (-β v) +
      -Real.log (NumberField.HeightOneSpectrum.adicAbv F v N)).Finite :=
    (hb1.union hb2).subset (Function.support_add _ _)
  have hb4 : (Function.support fun v => ((k : ℕ) : ℝ) *
      ∑ᶠ (y : AlgPt Y) (_ : below y.1 = x), A.lg v (Ext.instNonempty v).some y).Finite :=
    hS.subset fun v hv h0 => hv (by simp [h0])
  have hFsum := finsum_le_finsum_of_finite hb3 hb4 hFin
  rw [finsum_add_distrib hb1 hb2, ← mul_finsum, ← mul_finsum, finsum_neg_distrib, finsum_neg_distrib] at hFsum
  have hAsum := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hArch σ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib,
    Finset.sum_neg_distrib] at hAsum
  have hdite : (∑ᶠ v : HeightOneSpectrum (𝓞 F), if h : Nonempty (Ext v) then
      ∑ᶠ (y : AlgPt Y) (_ : below y.1 = x), A.lg v h.some y else 0) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), ∑ᶠ (y : AlgPt Y) (_ : below y.1 = x), A.lg v (Ext.instNonempty v).some y :=
    finsum_congr fun v => dif_pos (Ext.instNonempty v)
  have hn : (0 : ℝ) < ((A.n : ℕ) : ℝ) := Nat.cast_pos.2 A.n.pos
  have hF : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0)
  rw [Adl.ht, hdite, hA, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hn hF]
end GlobalTheory.TrueGeo.HtEvalUp
