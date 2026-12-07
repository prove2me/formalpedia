-- Prove2me | Definitions.hex_6f.hex_93.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_TermAff
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_TermAff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T18:35:05.569661+00:00
-- url     : https://prove2.me/theorems/6f9316c5-0c69-5bca-acfa-a85c22955e05
-- title:
--   Term Aff
-- statement:
--   Definitions and structural lemmas for Term Aff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/TermAff.lean

import Mathlib
import Definitions.hex_6e.hex_a3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_FV
import Definitions.hex_10.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HdgAffIso
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Definitions.hex_a0.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedRestrictPullBijectiveStatement
import Definitions.hex_c3.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsRestrictOpenBijectiveStatement
import Definitions.hex_06.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictGradedPullNaturalStatement
import Definitions.hex_87.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_HodgeAffineIsoType
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_ba.hex_c2.Thm_CrystallineSemistableComparison_Om_L2_hodge_affine_iso_sign
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_ae.hex_c3.Thm_GlobalTheory_CechDR_SemiHom_mOm_mOm
import Theorems.hex_98.hex_70.Thm_GlobalTheory_CechDR_SemiHom_of_algHom
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d6.hex_3f.Thm_GlobalTheory_HodgeCoh_HdR_pull_comp
import Theorems.hex_eb.hex_71.Thm_GlobalTheory_HodgeCoh_HypF_pull_comp
import Theorems.hex_e2.hex_f0.Thm_GlobalTheory_HodgeCoh_Hyp_pull_comp
import Theorems.hex_4c.hex_44.Thm_GlobalTheory_HodgeCoh_totH_succ
import Theorems.hex_e9.hex_74.Thm_GlobalTheory_HodgeCoh_totH_zero
import Theorems.hex_14.hex_1f.Thm_GlobalTheory_HodgeCoh_totV_zero
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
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
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_a7.hex_ba.Thm_GlobalTheory_Segre_IsWideProduct_resLE
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_2b.hex_4f.Thm_GlobalTheory_T_forms_restrict_open_bijective
import Theorems.hex_4d.hex_f1.Thm_GlobalTheory_T_graded_restrict_pull_bijective
import Theorems.hex_5a.hex_59.Thm_GlobalTheory_T_restrict_graded_pull_natural
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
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
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
import Theorems.hex_e1.hex_5d.Thm_GroundTheory_Arith_Etale_openIncl_left
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_dc.hex_7a.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_succ
import Theorems.hex_af.hex_34.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_zero
import Theorems.hex_e3.hex_67.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_zero_zero
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HodgeCoh.totH_succ
attribute [local simp] GlobalTheory.HodgeCoh.totH_zero
attribute [local simp] GlobalTheory.HodgeCoh.totV_zero
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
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
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] GroundTheory.Arith.Etale.openInclLE_left
attribute [local simp] GroundTheory.Arith.Etale.openIncl_left
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_succ
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_zero_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Glob GlobalTheory.CompanionTheory.CechSerre
universe w
noncomputable section
namespace CrystallineSemistableComparison.Om.Nt2.TermAff
theorem mOm_four {K A B₁ B₂ B₃ B₄ C₁ C₂ C₃ : Type} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B₁] [Algebra K B₁] [CommRing B₂] [Algebra K B₂] [CommRing B₃] [Algebra K B₃] [CommRing B₄] [Algebra K B₄]
    [CommRing C₁] [Algebra K C₁] [CommRing C₂] [Algebra K C₂] [CommRing C₃] [Algebra K C₃]
    {α₁ : A →+* B₁} {α₂ : B₁ →+* B₂} {α₃ : B₂ →+* B₃} {α₄ : B₃ →+* B₄}
    {β₁ : A →+* C₁} {β₂ : C₁ →+* C₂} {β₃ : C₂ →+* C₃} {β₄ : C₃ →+* B₄}
    (h₁ : SemiHom (RingHom.id K) α₁) (h₂ : SemiHom (RingHom.id K) α₂) (h₃ : SemiHom (RingHom.id K) α₃) (h₄ : SemiHom (RingHom.id K) α₄)
    (k₁ : SemiHom (RingHom.id K) β₁) (k₂ : SemiHom (RingHom.id K) β₂) (k₃ : SemiHom (RingHom.id K) β₃) (k₄ : SemiHom (RingHom.id K) β₄)
    (e : ∀ b, α₄ (α₃ (α₂ (α₁ b))) = β₄ (β₃ (β₂ (β₁ b)))) {j : ℕ} (x : Om K A j) :
    h₄.mOm j (h₃.mOm j (h₂.mOm j (h₁.mOm j x))) = k₄.mOm j (k₃.mOm j (k₂.mOm j (k₁.mOm j x))) := by
  have a₂ : SemiHom (RingHom.id K) (α₂.comp α₁) := h₁.comp h₂
  have a₃ : SemiHom (RingHom.id K) (α₃.comp (α₂.comp α₁)) := a₂.comp h₃
  have a₄ : SemiHom (RingHom.id K) (α₄.comp (α₃.comp (α₂.comp α₁))) := a₃.comp h₄
  have b₂ : SemiHom (RingHom.id K) (β₂.comp β₁) := k₁.comp k₂
  have b₃ : SemiHom (RingHom.id K) (β₃.comp (β₂.comp β₁)) := b₂.comp k₃
  have b₄ : SemiHom (RingHom.id K) (β₄.comp (β₃.comp (β₂.comp β₁))) := b₃.comp k₄
  have e' : α₄.comp (α₃.comp (α₂.comp α₁)) = β₄.comp (β₃.comp (β₂.comp β₁)) := RingHom.ext e
  rw [SemiHom.mOm_mOm h₁ h₂ a₂ (fun _ => rfl), SemiHom.mOm_mOm a₂ h₃ a₃ (fun _ => rfl), SemiHom.mOm_mOm a₃ h₄ a₄ (fun _ => rfl),
    SemiHom.mOm_mOm k₁ k₂ b₂ (fun _ => rfl), SemiHom.mOm_mOm b₂ k₃ b₃ (fun _ => rfl), SemiHom.mOm_mOm b₃ k₄ b₄ (fun _ => rfl)]
  have key : ∀ (γ δ : A →+* B₄) (hγ : SemiHom (RingHom.id K) γ) (hδ : SemiHom (RingHom.id K) δ), γ = δ → hγ.mOm j x = hδ.mOm j x := by
    intro γ δ hγ hδ h
    subst h
    rfl
  exact key _ _ a₄ b₄ e'
section Forms
variable {K : Type} [CommRing K] {X Y : Scheme.{0}}
def fb (q : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) (a : ℕ) : OmU q V a →ₗ[K] OmU (V.ι ≫ q) ⊤ a :=
  (formRes (V.ι ≫ q) (show (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V by simp) a).comp (formPull (f := V.ι) rfl V a)
theorem fb_bij (q : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) (a : ℕ) : Function.Bijective (fb q V a) :=
  GlobalTheory.T.forms_restrict_open_bijective q V a
theorem over_res {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K)} {u : X ⟶ Y} (hu : u ≫ p = q)
    {V : X.Opens} {W : Y.Opens} (h : V ≤ u ⁻¹ᵁ W) : u.resLE W V h ≫ (W.ι ≫ p) = V.ι ≫ q := by
  rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hu]
theorem fb_nat {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K)} {u : X ⟶ Y} (hu : u ≫ p = q)
    {V : X.Opens} {W : Y.Opens} (h : V ≤ u ⁻¹ᵁ W) (a : ℕ) (ω : OmU p W a) :
    fb q V a (formRes q h a (formPull hu W a ω)) =
      formRes (V.ι ≫ q) (show (⊤ : V.toScheme.Opens) ≤ (u.resLE W V h) ⁻¹ᵁ ⊤ by simp) a
        (formPull (over_res hu h) ⊤ a (fb p W a ω)) := by
  refine mOm_four (semiHom_appSec hu W) (SemiHom.of_algHom (Sec.res q h)) (semiHom_appSec rfl V)
    (SemiHom.of_algHom (Sec.res (V.ι ≫ q) _))
    (semiHom_appSec rfl W) (SemiHom.of_algHom (Sec.res (W.ι ≫ p) _)) (semiHom_appSec (over_res hu h) ⊤)
    (SemiHom.of_algHom (Sec.res (V.ι ≫ q) _)) (fun b => ?_) ω
  have hT1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  have hT2 : (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W := by simp
  have hT3 : (⊤ : V.toScheme.Opens) ≤ (u.resLE W V h) ⁻¹ᵁ ⊤ := by simp
  have key : ∀ (f g : V.toScheme ⟶ Y) (hfg : f = g) (e : ⊤ ≤ f ⁻¹ᵁ W) (e' : ⊤ ≤ g ⁻¹ᵁ W), f.appLE W ⊤ e = g.appLE W ⊤ e' := by
    intro f g hfg e e'
    subst hfg
    rfl
  have e1 := Scheme.Hom.appLE_comp_appLE V.ι u W V ⊤ h hT1
  have e2 := Scheme.Hom.appLE_comp_appLE (u.resLE W V h) W.ι W ⊤ ⊤ hT2 hT3
  have e3 := key _ _ (Scheme.Hom.resLE_comp_ι u h).symm
    (hT1.trans (V.ι.preimage_mono h)) ((hT3.trans ((u.resLE W V h).preimage_mono hT2)))
  exact congrArg (fun φ => φ.hom b) (e1.trans (e3.trans e2.symm))
end Forms
section Main
variable {K : Type} [Field K] {X Y : Scheme.{0}}
abbrev trM (q : X ⟶ Spec (CommRingCat.of K)) (s a : ℕ) :
    CH.Mor (HT.grT (smFun X q) a) ((KS q s {⊤}).ι ⋙ HT.grT (smFun X q) a) (RingHom.id K) :=
  CH.Mor.restrict (HT.grT (smFun X q) a) (KS q s {⊤}).ι
theorem trM_bij (q : X ⟶ Spec (CommRingCat.of K)) (s a : ℕ) (h : a < s) (n : ℕ) : Function.Bijective ((trM q s a).pull n) :=
  GlobalTheory.T.graded_restrict_pull_bijective q {⊤} (by simp) a s h n
theorem ks_top {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K)} (r : X ⟶ Y) (hr : r ≫ p = q) (s a : ℕ)
    (T) (hT : KS q s {⊤} T) : KS p s {⊤} ((pullM r hr a).G.obj T) :=
  ⟨hT.1, ⊤, rfl, le_of_eq rfl⟩
theorem trM_nat {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K)} (r : X ⟶ Y) (hr : r ≫ p = q) (s a n : ℕ)
    (hG : ∀ T, KS q s {⊤} T → KS p s {⊤} ((pullM r hr a).G.obj T)) (z : CH.H (HT.grT (smFun Y p) a) n) :
    (morU (pullM r hr a) (U := KS p s {⊤}) (U' := KS q s {⊤}) hG).pull n ((trM p s a).pull n z) =
      (trM q s a).pull n ((pullM r hr a).pull n z) := by
  have h1 := (P.pull_comp (σ'' := RingHom.id K) (trM p s a) (morU (pullM r hr a) (U := KS p s {⊤}) (U' := KS q s {⊤}) hG) n z).1
  have h2 := (P.pull_comp (σ'' := RingHom.id K) (pullM r hr a) (trM q s a) n z).1
  rw [← h1, ← h2]
  rfl
def tq (e : ∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [IsAffine X] [Smooth q] (a : ℕ), HT.Hdg q a a ≃ₗ[K] OmU q ⊤ a)
    (m : ∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) (s a : ℕ),
      CH.Mor ((KS (V.ι ≫ q) s {⊤}).ι ⋙ HT.grT (smFun V.toScheme (V.ι ≫ q)) a) ((KS q s {V}).ι ⋙ HT.grT (smFun X q) a)
        (RingHom.id K))
    (hm : ∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) (s a n : ℕ), Function.Bijective ((m q V s a).pull n))
    (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q] (V : X.Opens) (hV : IsAffineOpen V) (a : ℕ) :
    CH.H (FV q V a) a ≃ₗ[K] OmU q V a :=
  haveI : IsAffine V.toScheme := hV
  (LinearEquiv.ofBijective ((m q V (a + 1) a).pull a) (hm q V (a + 1) a a)).symm ≪≫ₗ
    (LinearEquiv.ofBijective ((trM (V.ι ≫ q) (a + 1) a).pull a) (trM_bij _ _ _ (Nat.lt_succ_self a) a)).symm ≪≫ₗ
      e (V.ι ≫ q) a ≪≫ₗ (LinearEquiv.ofBijective (fb q V a) (fb_bij q V a)).symm
theorem tq_spec (e : ∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [IsAffine X] [Smooth q] (a : ℕ), HT.Hdg q a a ≃ₗ[K] OmU q ⊤ a)
    (m : ∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) (s a : ℕ),
      CH.Mor ((KS (V.ι ≫ q) s {⊤}).ι ⋙ HT.grT (smFun V.toScheme (V.ι ≫ q)) a) ((KS q s {V}).ι ⋙ HT.grT (smFun X q) a)
        (RingHom.id K))
    (hm : ∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) (s a n : ℕ), Function.Bijective ((m q V s a).pull n))
    (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q] (V : X.Opens) (hV : IsAffineOpen V) (a : ℕ) (z : HT.Hdg (V.ι ≫ q) a a) :
    haveI : IsAffine V.toScheme := hV
    fb q V a (tq e m hm q V hV a ((m q V (a + 1) a).pull a ((trM (V.ι ≫ q) (a + 1) a).pull a z))) = e (V.ι ≫ q) a z := by
  haveI : IsAffine V.toScheme := hV
  have h1 := (LinearEquiv.ofBijective ((m q V (a + 1) a).pull a) (hm q V (a + 1) a a)).symm_apply_apply
    ((trM (V.ι ≫ q) (a + 1) a).pull a z)
  have h2 := (LinearEquiv.ofBijective ((trM (V.ι ≫ q) (a + 1) a).pull a) (trM_bij _ _ _ (Nat.lt_succ_self a) a)).symm_apply_apply z
  have h4 : tq e m hm q V hV a ((m q V (a + 1) a).pull a ((trM (V.ι ≫ q) (a + 1) a).pull a z)) =
      (LinearEquiv.ofBijective (fb q V a) (fb_bij q V a)).symm (e (V.ι ≫ q) a z) := by
    refine congrArg (fun w => (LinearEquiv.ofBijective (fb q V a) (fb_bij q V a)).symm (e (V.ι ≫ q) a w)) ?_
    exact (congrArg (LinearEquiv.ofBijective ((trM (V.ι ≫ q) (a + 1) a).pull a) (trM_bij _ _ _ (Nat.lt_succ_self a) a)).symm h1).trans h2
  rw [h4]
  exact (LinearEquiv.ofBijective (fb q V a) (fb_bij q V a)).apply_symm_apply _
end Main
set_option maxHeartbeats 400000 in

theorem term_aff : ∀ (K : Type) [Field K] [CharZero K],
    ∃ t : ∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q] (V : X.Opens), IsAffineOpen V → ∀ a : ℕ,
      CH.H (FV q V a) a ≃ₗ[K] OmU q V a,
    ∀ {X Y : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (p : Y ⟶ Spec (CommRingCat.of K)) [Smooth q] [Smooth p]
      (u : X ⟶ Y) (hu : u ≫ p = q) (V : X.Opens) (W : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : V ≤ u ⁻¹ᵁ W)
      (a : ℕ) (hG : ∀ T, KS q (a + 1) {V} T → KS p (a + 1) {W} ((pullM u hu a).G.obj T)) (x : CH.H (FV p W a) a),
      t q V hV a ((morU (pullM u hu a) (U := KS p (a + 1) {W}) (U' := KS q (a + 1) {V}) hG).pull a x) =
        formRes q h a (formPull hu W a (t p W hW a x)) := by
  intro K _ _
  obtain ⟨e, ε, -, he, -, -⟩ := CrystallineSemistableComparison.Om.L2.hodge_affine_iso_sign K
  obtain ⟨m, hm, hn⟩ := GlobalTheory.T.restrict_graded_pull_natural K
  refine ⟨fun q _ V hV a => tq (@e) (@m) (@hm) q V hV a, ?_⟩
  intro X Y q p _ _ u hu V W hV hW h a hG x
  haveI : IsAffine V.toScheme := hV
  haveI : IsAffine W.toScheme := hW
  obtain ⟨y, rfl⟩ := (hm p W (a + 1) a a).2 x
  obtain ⟨z, rfl⟩ := (trM_bij (W.ι ≫ p) (a + 1) a (Nat.lt_succ_self a) a).2 y
  have hh := over_res hu h
  have hG' := ks_top (u.resLE W V h) hh (a + 1) a
  refine (fb_bij q V a).1 ?_
  have s1 := hn q p u hu V W h hh (a + 1) a hG hG' a ((trM (W.ι ≫ p) (a + 1) a).pull a z)
  have s2 := trM_nat (u.resLE W V h) hh (a + 1) a a hG' z
  have s3 := tq_spec (@e) (@m) (@hm) q V hV a ((pullM (u.resLE W V h) hh a).pull a z)
  have s4 := tq_spec (@e) (@m) (@hm) p W hW a z
  have s5 := fb_nat hu h a (tq (@e) (@m) (@hm) p W hW a ((m p W (a + 1) a).pull a ((trM (W.ι ≫ p) (a + 1) a).pull a z)))
  have s6 := he _ _ (u.resLE W V h) hh a z
  have s7 := s1.symm.trans (congrArg ((m q V (a + 1) a).pull a) s2)
  have s8 := (congrArg (fun w => fb q V a (tq (@e) (@m) (@hm) q V hV a w)) s7).trans s3
  have s9 := s5.trans (congrArg (fun w => formRes (V.ι ≫ q) (show (⊤ : V.toScheme.Opens) ≤ (u.resLE W V h) ⁻¹ᵁ ⊤ by simp) a
        (formPull (over_res hu h) ⊤ a w)) s4)
  exact s8.trans (s6.trans s9.symm)
end CrystallineSemistableComparison.Om.Nt2.TermAff
example : type_of% CrystallineSemistableComparison.Om.Nt2.TermAff.term_aff := CrystallineSemistableComparison.Om.Nt2.TermAff.term_aff


