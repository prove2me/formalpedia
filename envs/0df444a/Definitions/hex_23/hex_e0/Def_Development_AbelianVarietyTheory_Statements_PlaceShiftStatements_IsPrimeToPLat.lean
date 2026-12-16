-- Prove2me | Definitions.hex_23.hex_e0.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsPrimeToPLat
-- name    : Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsPrimeToPLat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:27:46.664882+00:00
-- url     : https://prove2.me/theorems/23e0e773-7a72-5258-a6d3-fa79559b8279
-- title:
--   Is Prime To PLat
-- statement:
--   Definitions and structural lemmas for Is Prime To PLat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/IsPrimeToPLat.lean

import Mathlib
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TwoNeZeroClosure
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_AddLaw_Represents_equiv
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_23.hex_b9.Thm_GlobalTheory_AmpleBasis_Extends_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_42.hex_d1.Thm_GlobalTheory_BddArc_AbsSumAt_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_Ex_TwNest_Mult_mul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_FrameCmp_Rel_mul
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_FrameFinite_Det_mul
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_4a.hex_e9.Thm_GlobalTheory_MatchRigid_IsTransport_equiv
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_MumFam_LinHom_comp
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_dd.hex_de.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_add
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_2e.hex_b5.Thm_GlobalTheory_PerfdLat_ConstTate_Stable_add
import Theorems.hex_65.hex_23.Thm_GlobalTheory_PerfdLat_ConstTate_Stable_mul
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_ab.hex_1c.Thm_GlobalTheory_RigidGeneric_Agr_mul
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RigidGeneric_Pulls_mul
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_f7.hex_2b.Thm_GlobalTheory_SS_ArcInf_Red_mul
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_0a.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_mul
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_60.hex_99.Thm_GlobalTheory_Specialise_Specializes_mul
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_SymFrame_HasGen_mul
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_25.hex_ee.Thm_GlobalTheory_TauTwist_QkRel_equiv
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ThickIso_Rel_mul
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_e4.hex_05.Thm_GlobalTheory_TorusCube_HasVal_mul
import Theorems.hex_1e.hex_40.Thm_GlobalTheory_TorusElliptic_Rapid_mul
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_77.hex_55.Thm_GlobalTheory_UT_CoefField_HE_mul
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_f8.hex_69.Thm_GlobalTheory_UT_PhiOrder_Rep_mul
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_e7.hex_3b.Thm_GlobalTheory_UT_SymFrame_GRep_mul
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_97.hex_49.Thm_GlobalTheory_WeilCube_IsRatio_rosati
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_19.hex_14.Thm_GlobalTheory_ZH_FrameNorm_Reg_mul
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_ZH_PowSec_Reg_mul
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_1b.hex_31.Thm_GlobalTheory_ZH_TorusVal_NormIs_mul
import Theorems.hex_93.hex_88.Thm_GlobalTheory_ZH_TwSec_Cob_mul
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.AV.LTors GlobalTheory.PDivGroup GlobalTheory.Dieu
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.IsogParam
def zpW (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] : ℤ_[p] →+* WittVector p k :=
  (WittVector.map (ZMod.castHom (dvd_refl p) k)).comp (WittVector.equiv p).symm.toRingHom
abbrev eh {k : Type} [Field k] {A : AbVar k} (x : End A) : A.X ⟶ A.X := Hom.hom (A := A) (B := A) x
def oactOf {k : Type} [Field k] {C : Type} [CommRing C] (A : AbVar k) (φ : C →+* End A) : OAct C A.X where
  act c := eh (φ c)
  hom c := inferInstance
  one := by rw [map_one]; rfl
  mul a b := by rw [mul_comm, map_mul]; rfl
  add a b := by rw [map_add]; rfl
structure Pt (p : ℕ) {k : Type} [Field k] {O : Type} [Ring O] (star : O ≃+* Oᵐᵒᵖ) (A₀ : AbVar k)
    (ι₀ : O →+* End A₀) (c₀ : Pic A₀.X.left) where

  A : AbVar k

  act : O →+* End A

  c : Pic A.X.left
  ample : IsAmpleCls c
  rosati : ∀ b : O, IsAdj (A := A) (B := A) c c (act b) 1 (act (star b).unop)
  primeToP : ∃ e : ℕ, e.Coprime p ∧ ∀ (Y : Over (Sp k)) (x : Y ⟶ A.X),
    AbVar.lam c (fst Y A.X ≫ x) (snd Y A.X) = 0 → x ^ e = 1

  f : A₀ ⟶ A

  N : ℕ
  N_pos : 0 < N
  isog : IsIsogeny f
  lin : ∀ b : O, ι₀ b ≫ f = f ≫ act b

  den : ℕ

  num : ℕ
  den_pos : 0 < den
  num_pos : 0 < num
  pol : den • AbVar.lam c (fst A₀.X A₀.X ≫ f.hom) (snd A₀.X A₀.X ≫ f.hom) = num • AbVar.lam c₀ (fst A₀.X A₀.X) (snd A₀.X A₀.X)
section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
variable {O : Type} [Ring O] {star : O ≃+* Oᵐᵒᵖ} {A₀ : AbVar k} {ι₀ : O →+* End A₀} {c₀ : Pic A₀.X.left}
def Pt.mOf (P : Pt p star A₀ ι₀ c₀) : ℤ := padicValRat p ((P.num : ℚ) / (P.den * P.N ^ 2))
def latl (P : Pt p star A₀ ι₀ c₀) (l : ℕ) [Fact l.Prime] : Submodule ℤ_[l] (Vl l A₀) :=
  Submodule.comap ((vmap l P.f).restrictScalars ℤ_[l]) (LinearMap.range ((P.N : ℤ_[l]) • tv l P.A))
variable (p) in

def IsPrimeToPLat (ι₀ : O →+* End A₀) (L : ∀ (l : ℕ) [Fact l.Prime], Submodule ℤ_[l] (Vl l A₀)) : Prop :=
  (∀ (l : ℕ) [Fact l.Prime], l ≠ p → (L l).FG ∧ Submodule.span ℚ_[l] (L l : Set (Vl l A₀)) = ⊤ ∧
      ∀ (b : O), ∀ x ∈ L l, vmap l (ι₀ b) x ∈ L l) ∧
    Set.Finite {l : ℕ | ∃ h : l.Prime, haveI := Fact.mk h; L l ≠ LinearMap.range (tv l A₀)}
variable [CharP k p] [PerfectRing k p]
abbrev VM (T : Theory p) (G : PDivGroup p k) : Type :=
  FractionRing (WittVector p k) ⊗[WittVector p k] T.M G
def incl (T : Theory p) (G : PDivGroup p k) : T.M G →ₗ[WittVector p k] VM T G :=
  TensorProduct.mk (WittVector p k) (FractionRing (WittVector p k)) (T.M G) 1
def latp (T : Theory p) {G₀ : PDivGroup p k} (t₀ : G₀.TorsionTower A₀.X) (P : Pt p star A₀ ι₀ c₀)
    {G : PDivGroup p k} (t : G.TorsionTower P.A.X) : Submodule (WittVector p k) (VM T G₀) :=
  Submodule.comap ((P.N : WittVector p k) • LinearMap.id)
    (Submodule.map (incl T G₀) (LinearMap.range (T.map (t₀.map t P.f.hom))))
def halfV (T : Theory p) {G₀ : PDivGroup p k} (t₀ : G₀.TorsionTower A₀.X) (ω : End A₀) (ρ : ℤ_[p]) :
    Submodule (WittVector p k) (VM T G₀) :=
  (LinearMap.ker ((T.map (t₀.map t₀ (eh ω))).baseChange (FractionRing (WittVector p k)) -
    algebraMap (WittVector p k) (FractionRing (WittVector p k)) (zpW p k ρ) • LinearMap.id)).restrictScalars
      (WittVector p k)
def latu (T : Theory p) {G₀ : PDivGroup p k} (t₀ : G₀.TorsionTower A₀.X) (P : Pt p star A₀ ι₀ c₀)
    {G : PDivGroup p k} (t : G.TorsionTower P.A.X) (ω : End A₀) (ρ : ℤ_[p]) : Submodule (WittVector p k) (VM T G₀) :=
  latp T t₀ P t ⊓ halfV T t₀ ω ρ
def IsHalfLat (T : Theory p) {G₀ : PDivGroup p k} (t₀ : G₀.TorsionTower A₀.X) (ι₀ : O →+* End A₀) (ω : End A₀)
    (ρ : ℤ_[p]) (L : Submodule (WittVector p k) (VM T G₀)) : Prop :=
  ∃ (n : ℕ) (L' : Submodule (WittVector p k) (T.M G₀)),
    (∀ x, x ∈ L ↔ ((p : FractionRing (WittVector p k)) ^ n) • x ∈ L'.map (incl T G₀)) ∧
    (∀ m ∈ L', T.map (t₀.map t₀ (eh ω)) m = zpW p k ρ • m) ∧
    (∃ j : ℕ, ∀ m, T.map (t₀.map t₀ (eh ω)) m = zpW p k ρ • m → p ^ j • m ∈ L') ∧
    (∀ m ∈ L', T.F G₀ m ∈ L') ∧ (∀ m ∈ L', T.V G₀ m ∈ L') ∧
    ∀ (b : O), ∀ m ∈ L', T.map (t₀.map t₀ (eh (ι₀ b))) m ∈ L'
def lieDim (T : Theory p) {C : Type} [CommRing C] {A : AbVar k} {G : PDivGroup p k} (t : G.TorsionTower A.X)
    (φ : C →+* End A) (ω : C) (ρ : ℤ_[p]) (τ : C →+* k) : ℕ∞ :=
  let Mρ : Submodule (WittVector p k) (T.M G) :=
    LinearMap.ker (T.map (t.map t (eh (φ ω))) - zpW p k ρ • LinearMap.id)
  let VM : Submodule (WittVector p k) (T.M G) := Submodule.span (WittVector p k) (T.V G '' Mρ)
  let N : Submodule (WittVector p k) (T.M G) :=
    Submodule.span (WittVector p k) ((fun x => (p : WittVector p k) • x) '' Mρ) ⊔
      Submodule.span (WittVector p k)
        {y | ∃ x ∈ VM, ∃ c, y = T.map (t.map t (eh (φ c))) x - WittVector.teichmuller p (τ c) • x}
  Module.length (WittVector p k) (VM ⧸ N.comap VM.subtype)
end
def St : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : Theory p) (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [PerfectRing k p]
    (O : Type) [Ring O] (star : O ≃+* Oᵐᵒᵖ), (∀ x, (star (star x).unop).unop = x) →
    ∀ (C : Type) [CommRing C] [Algebra C O] (ω : C) (tr nm : ℤ),
    algebraMap C O ω + (star (algebraMap C O ω)).unop = tr →
    algebraMap C O ω * (star (algebraMap C O ω)).unop = nm →
    ¬ (p : ℤ) ∣ tr ^ 2 - 4 * nm → ∀ ρ : ℤ_[p], ρ ^ 2 - tr * ρ + nm = 0 →
    ∀ (A₀ : AbVar k) (ι₀ : O →+* End A₀) (c₀ : Pic A₀.X.left), 0 < A₀.dim → IsAmpleCls c₀ →
    (∀ b, IsAdj (A := A₀) (B := A₀) c₀ c₀ (ι₀ b) 1 (ι₀ (star b).unop)) →
    ∀ (G₀ : PDivGroup p k) (t₀ : G₀.TorsionTower A₀.X),
      (∀ P : Pt p star A₀ ι₀ c₀, IsPrimeToPLat p ι₀ (fun l _ => latl P l) ∧
        ∀ (G : PDivGroup p k) (t : G.TorsionTower P.A.X),
          IsHalfLat T t₀ ι₀ (ι₀ (algebraMap C O ω)) ρ (latu T t₀ P t (ι₀ (algebraMap C O ω)) ρ)) ∧
      (∀ (L : ∀ (l : ℕ) [Fact l.Prime], Submodule ℤ_[l] (Vl l A₀)) (Lu : Submodule (WittVector p k) (VM T G₀))
          (m : ℤ), IsPrimeToPLat p ι₀ L → IsHalfLat T t₀ ι₀ (ι₀ (algebraMap C O ω)) ρ Lu →
        ∃ P : Pt p star A₀ ι₀ c₀, (∀ (l : ℕ) [Fact l.Prime], l ≠ p → latl P l = L l) ∧
          (∃ (G : PDivGroup p k) (t : G.TorsionTower P.A.X), latu T t₀ P t (ι₀ (algebraMap C O ω)) ρ = Lu) ∧
          P.mOf = m) ∧
      (∀ P P' : Pt p star A₀ ι₀ c₀, (∀ (l : ℕ) [Fact l.Prime], l ≠ p → latl P l = latl P' l) →
        (∃ (G : PDivGroup p k) (t : G.TorsionTower P.A.X) (G' : PDivGroup p k) (t' : G'.TorsionTower P'.A.X),
          latu T t₀ P t (ι₀ (algebraMap C O ω)) ρ = latu T t₀ P' t' (ι₀ (algebraMap C O ω)) ρ) →
        P.mOf = P'.mOf →
        ∃ e : P.A ≅ P'.A, P'.N • (P.f ≫ e.hom) = P.N • P'.f ∧ (∀ b, P.act b ≫ e.hom = e.hom ≫ P'.act b) ∧
          ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime p ∧ b.Coprime p ∧
            a • AbVar.lam P'.c (fst P.A.X P.A.X ≫ e.hom.hom) (snd P.A.X P.A.X ≫ e.hom.hom) =
              b • AbVar.lam P.c (fst P.A.X P.A.X) (snd P.A.X P.A.X)) ∧
      (∀ (P P' : Pt p star A₀ ι₀ c₀) (e : P.A ≅ P'.A), P'.N • (P.f ≫ e.hom) = P.N • P'.f →
        (∀ b, P.act b ≫ e.hom = e.hom ≫ P'.act b) →
        (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime p ∧ b.Coprime p ∧
            a • AbVar.lam P'.c (fst P.A.X P.A.X ≫ e.hom.hom) (snd P.A.X P.A.X ≫ e.hom.hom) =
              b • AbVar.lam P.c (fst P.A.X P.A.X) (snd P.A.X P.A.X)) →
        (∀ (l : ℕ) [Fact l.Prime], l ≠ p → latl P l = latl P' l) ∧
        (∀ (G : PDivGroup p k) (t : G.TorsionTower P.A.X) (G' : PDivGroup p k) (t' : G'.TorsionTower P'.A.X),
          latu T t₀ P t (ι₀ (algebraMap C O ω)) ρ = latu T t₀ P' t' (ι₀ (algebraMap C O ω)) ρ) ∧
        P.mOf = P'.mOf) ∧
      ∀ (A : AbVar k) (act : O →+* End A) (G : PDivGroup p k) (t : G.TorsionTower A.X) (τ : C →+* k),
        τ ω = WittVector.constantCoeff (zpW p k ρ) → ∀ n : ℕ,
          (LieMult (oactOf A (act.comp (algebraMap C O))) (𝟙 (Sp k)) τ n ↔
            lieDim T t (act.comp (algebraMap C O)) ω ρ τ = n)
end GlobalTheory.IsogParam


