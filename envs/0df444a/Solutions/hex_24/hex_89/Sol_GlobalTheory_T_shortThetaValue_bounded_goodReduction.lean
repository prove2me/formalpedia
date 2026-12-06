-- Prove2me | solution 1 for GlobalTheory.T.shortThetaValue_bounded_goodReduction
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:27:53.409968+00:00
-- url     : https://prove2.me/submissions/23775868-55cc-405b-8c12-5f1df3a594bd

import Mathlib
import Definitions.hex_41.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ShortThetaValueBoundedGoodReduction
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_b9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ShortThetaValueBoundedGoodReductionStatement
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_59.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoTermComparisonRestrictScalars
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Theorems.hex_d0.hex_cd.Thm_Formalism_L2_Pj_int_val
import Theorems.hex_9e.hex_76.Thm_Formalism_L2_PjFree_mem_range_of_vV_nonneg
import Theorems.hex_51.hex_7f.Thm_GlobalTheory_AbLaw_CechOne_toCech_apply
import Theorems.hex_67.hex_f4.Thm_GlobalTheory_AbLaw_PerfOfModel_iSup_preimage
import Theorems.hex_e8.hex_83.Thm_GlobalTheory_AbLaw_PerfOfModel_termMap_bijOn
import Theorems.hex_a0.hex_03.Thm_GlobalTheory_AbLaw_SecOn_existsUnique_glue
import Theorems.hex_1a.hex_53.Thm_GlobalTheory_AbLaw_SecOnR_ext_of_cover
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_AbLaw_SecOnR_pull_restrict
import Theorems.hex_1c.hex_45.Thm_GlobalTheory_AbLaw_cechLB_d
import Theorems.hex_74.hex_54.Thm_GlobalTheory_AbLaw_secCubeBaseChange_app_tmul
import Theorems.hex_95.hex_a4.Thm_GlobalTheory_AbLaw_secTermBaseChange_tmul
import Theorems.hex_9c.hex_4d.Thm_GlobalTheory_ArcQ_FrBC_dual_alg
import Theorems.hex_a3.hex_18.Thm_GlobalTheory_ArcQ_FrBC_dual_comp
import Theorems.hex_d5.hex_4b.Thm_GlobalTheory_ArcQ_FrBC_exists_isoMaps_cancel
import Theorems.hex_ff.hex_37.Thm_GlobalTheory_ArcQ_FrBC_gs_of_isoMaps
import Theorems.hex_fc.hex_08.Thm_GlobalTheory_ArcQ_FrUniq_isoMaps_iff
import Theorems.hex_be.hex_76.Thm_GlobalTheory_ArcQ_FrUniq_tie_iff
import Theorems.hex_85.hex_37.Thm_GlobalTheory_ArcQ_FrUniq_tie_pull
import Theorems.hex_ac.hex_4f.Thm_GlobalTheory_ArcQBC_through_iff
import Theorems.hex_74.hex_be.Thm_GlobalTheory_BoxExpansion_isoRel_of_val
import Theorems.hex_9b.hex_67.Thm_GlobalTheory_BoxExpansion_isoRel_val
import Theorems.hex_e9.hex_17.Thm_GlobalTheory_ClosedValuedField_exists_field_over_cdvr
import Theorems.hex_54.hex_f9.Thm_GlobalTheory_ConstFam_expandsAt_add
import Theorems.hex_e5.hex_6e.Thm_GlobalTheory_ConstFam_expandsAt_smul
import Theorems.hex_7a.hex_b1.Thm_GlobalTheory_ConstFam_resF_injective
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_EndDivisible_gs_appLE
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_a6.hex_a1.Thm_GlobalTheory_FamFree_exists_fam_single
import Theorems.hex_95.hex_50.Thm_GlobalTheory_FieldBaseChange_expandsG_bijective
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_FramedBaseChange_chart_le
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_57.hex_c2.Thm_GlobalTheory_FramedBaseChange_spMap_spMap
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_6a.hex_92.Thm_GlobalTheory_GeneratorFrame_exists_spanning
import Theorems.hex_ae.hex_59.Thm_GlobalTheory_GeneratorFrame_gs_isoMaps
import Theorems.hex_88.hex_23.Thm_GlobalTheory_GeneratorFrame_secLin_of_secScal
import Theorems.hex_3b.hex_e9.Thm_GlobalTheory_GeneratorNu_nuGe_of_thFrame
import Theorems.hex_ab.hex_85.Thm_GlobalTheory_GenericGenerated_gs_secOfIso
import Theorems.hex_06.hex_76.Thm_GlobalTheory_GenericSectionBasis_exists_inv_iso
import Theorems.hex_1f.hex_ad.Thm_GlobalTheory_GermDiv_cst_zero
import Theorems.hex_4a.hex_bc.Thm_GlobalTheory_GoodThetaBound_hv_bound
import Theorems.hex_34.hex_ed.Thm_GlobalTheory_GoodThetaBound_inV_of_ext
import Theorems.hex_ab.hex_a7.Thm_GlobalTheory_GoodThetaBound_reach_of_isUUOver
import Theorems.hex_c0.hex_68.Thm_GlobalTheory_GoodThetaBound_root_pow_sq
import Theorems.hex_34.hex_ff.Thm_GlobalTheory_GoodThetaBound_scalar_cases
import Theorems.hex_26.hex_09.Thm_GlobalTheory_GoodThetaBound_splitModel_of_good
import Theorems.hex_24.hex_c0.Thm_GlobalTheory_GtBaseChange_isGt_extBC
import Theorems.hex_46.hex_5e.Thm_GlobalTheory_HarmonicAny_map_shortValAt
import Theorems.hex_e4.hex_df.Thm_GlobalTheory_IndivisibleSection_exists_pull_val
import Theorems.hex_05.hex_7c.Thm_GlobalTheory_IndivisibleSection_exists_secBGenerates
import Theorems.hex_d3.hex_f2.Thm_GlobalTheory_IndivisibleSection_secIsMul_of_sval
import Theorems.hex_98.hex_eb.Thm_GlobalTheory_IndivisibleSection_sval_of_secIsMul
import Theorems.hex_e9.hex_02.Thm_GlobalTheory_IntChartTrunc_exists_intChart_frTrunc
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_ed.hex_7a.Thm_GlobalTheory_LN_exists_polAV_of_polAt
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_61.hex_2c.Thm_GlobalTheory_PlaceExtField_exists_cdvr_finite_extension
import Theorems.hex_6c.hex_70.Thm_GlobalTheory_PlaceInt_hv_linear
import Theorems.hex_2f.hex_49.Thm_GlobalTheory_PlaceInt_zero_le_val_of_pow_eq_one
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_96.hex_4d.Thm_GlobalTheory_PtTie_exists_mulEquiv_ptTieF
import Theorems.hex_f0.hex_39.Thm_GlobalTheory_RatData_exists_thetaVal_data
import Theorems.hex_c0.hex_19.Thm_GlobalTheory_ReachRegular_isNormPull_baseChange
import Theorems.hex_f4.hex_5f.Thm_GlobalTheory_ReachRegular_isSymAct_baseChange
import Theorems.hex_ad.hex_a2.Thm_GlobalTheory_Reg_ChartInhab_eps_hom
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_Reg_ChartInhab_exists_rigIso
import Theorems.hex_2d.hex_3d.Thm_GlobalTheory_RegularGerm_regular_germ
import Theorems.hex_03.hex_91.Thm_GlobalTheory_SectionBaseChange_mem_nonzeroLocus
import Theorems.hex_ce.hex_a8.Thm_GlobalTheory_ShortAtField_finite_levQ
import Theorems.hex_1a.hex_07.Thm_GlobalTheory_SymActExpansion_exists_isos
import Theorems.hex_ec.hex_8c.Thm_GlobalTheory_SymActExpansion_isoCast_isGen
import Theorems.hex_84.hex_86.Thm_GlobalTheory_T_all_six_abelian_scheme_laws_hold
import Theorems.hex_b5.hex_a3.Thm_GlobalTheory_T_existsUnique_compatibleSection_expansion_integralFramedPoint
import Theorems.hex_df.hex_fa.Thm_GlobalTheory_T_exists_linearUniformisation_of_complete_dvr
import Theorems.hex_b7.hex_b8.Thm_GlobalTheory_T_expansion_integralSection_integral_noetherianLocal
import Theorems.hex_e6.hex_43.Thm_GlobalTheory_T_expansion_of_integral_section_is_integral
import Theorems.hex_30.hex_0c.Thm_GlobalTheory_T_integralChart_transport_to_framedPoint
import Theorems.hex_51.hex_05.Thm_GlobalTheory_T_integral_charts_complete_dvr
import Theorems.hex_cd.hex_be.Thm_GlobalTheory_T_normalised_pullback_section_nu_nonneg
import Theorems.hex_a8.hex_f9.Thm_GlobalTheory_T_section_regular_on_model_of_nu_nonneg
import Theorems.hex_b0.hex_19.Thm_GlobalTheory_T_torsion_rational_over_finite_extension_level_structure
import Theorems.hex_17.hex_19.Thm_GlobalTheory_ThetaBound_Ext_exists_restrict
import Theorems.hex_45.hex_95.Thm_GlobalTheory_ThetaBound_Prep_sab_extensions_iso
import Theorems.hex_91.hex_90.Thm_GlobalTheory_ThetaBound_Prep_vV_nonneg
import Theorems.hex_f9.hex_90.Thm_GlobalTheory_ThetaFinOrd_exists_scalar
import Theorems.hex_33.hex_f1.Thm_GlobalTheory_ThetaFinOrd_finOrd_iff
import Theorems.hex_69.hex_0f.Thm_GlobalTheory_ThetaLocalDomain_vanish_of_terms_mem
import Theorems.hex_03.hex_44.Thm_GlobalTheory_ThetaNu_isUnit_of_generates
import Theorems.hex_47.hex_ad.Thm_GlobalTheory_ThetaSectionTest_exists_nonzero_closed
import Theorems.hex_46.hex_6d.Thm_GlobalTheory_ThetaUnit_exists_eq_smul
import Theorems.hex_85.hex_ea.Thm_GlobalTheory_ThetaUnit_exists_eq_smul_group
import Theorems.hex_73.hex_71.Thm_GlobalTheory_ThetaUnit_exists_group_pt
import Theorems.hex_01.hex_7b.Thm_GlobalTheory_ThetaUnit_exists_integral_term
import Theorems.hex_3f.hex_f0.Thm_GlobalTheory_ThetaUnit_exists_mem_nonzeroLocus
import Theorems.hex_67.hex_7c.Thm_GlobalTheory_ThetaUnit_isUnit_gs_iff
import Theorems.hex_e8.hex_d9.Thm_GlobalTheory_ThetaUnit_isUnit_of_nonzeroOnSpecial
import Theorems.hex_db.hex_42.Thm_GlobalTheory_ThetaUnit_isUnit_sval
import Theorems.hex_d5.hex_49.Thm_GlobalTheory_ThetaUnit_nonzeroOnSpecial_of_mem
import Theorems.hex_f2.hex_87.Thm_GlobalTheory_ThetaUnit_secIsMul_iff
import Theorems.hex_6e.hex_51.Thm_GlobalTheory_ThetaUnit_secScal_one_iff
import Theorems.hex_20.hex_ef.Thm_GlobalTheory_TranslMove_base_comm
import Theorems.hex_84.hex_8c.Thm_GlobalTheory_TranslMove_exists_good_pt
import Theorems.hex_aa.hex_f3.Thm_GlobalTheory_TranslMove_exists_symLift
import Theorems.hex_45.hex_e3.Thm_GlobalTheory_TranslMove_pt_pow_eq_one
import Theorems.hex_95.hex_9c.Thm_GlobalTheory_UU_exists_degData_unif_unconditional
import Theorems.hex_32.hex_11.Thm_GlobalTheory_UnifAfterExt_isOpen_of_range_generic_subset
import Theorems.hex_d5.hex_39.Thm_GlobalTheory_UnifAfterExt_polAt_of_sabMap
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_VVRank_exists_isTwistPull
import Theorems.hex_d8.hex_fe.Thm_GlobalTheory_WeightDvd_dvd_on_group
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws
import Theorems.hex_2f.hex_b7.Thm_GlobalTheory_commonEigenvectors_flat_baseChange
import Theorems.hex_9a.hex_3b.Thm_GlobalTheory_expandsAt_sub
import Theorems.hex_1c.hex_9b.Thm_GlobalTheory_expansion_bijective_over_fields
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_c0.hex_80.Thm_GlobalTheory_gtCoord_isGt
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_lawsFieldsSeparately
import Theorems.hex_23.hex_19.Thm_GlobalTheory_psiUnitOn_abLocus_pel
import Theorems.hex_60.hex_5d.Thm_GlobalTheory_semiAbelian_model_determined_by_generic_fibre
import Theorems.hex_95.hex_04.Thm_GlobalTheory_thetaGrp_act_iterate_eq_of_pow_eq_one
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_twistBaseChange
import Theorems.hex_68.hex_59.Thm_GlobalTheory_twistBaseChange_and_valuation_statements
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_twisting_statements_of_laws
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_d2.hex_d1.Thm_P2M_GlobalTheory_GeneratorFrame_gs_appLE__126f9094b09f
import Theorems.hex_c4.hex_2e.Thm_P2M_GlobalTheory_IndivisibleSection_cst_mul__48f436d796ba
import Theorems.hex_e9.hex_54.Thm_P2M_GlobalTheory_IndivisibleSection_cst_one__21ea7f0379b8
import Theorems.hex_a5.hex_54.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_list_prod_tan__79ee0da3542e
import Theorems.hex_9c.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_dualLift
import Theorems.hex_d5.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_inj
import Theorems.hex_60.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_left
import Theorems.hex_25.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_map
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_3a.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanBC_alg
import Theorems.hex_81.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_scale
import Theorems.hex_66.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_spec
import Theorems.hex_2b.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_eig_iff
import Theorems.hex_13.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_inj
import Theorems.hex_3c.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_tmap
import Theorems.hex_e3.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_univChartLoc
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_f3.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_exists_QVal
import Theorems.hex_9e.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_of_sval
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff
import Theorems.hex_f0.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiFun_of
import Theorems.hex_14.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_secOfIso_spec
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_49.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_sub
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_79.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGt_of_iso
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_d9.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabCancel
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_ce.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_eq_iff
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_9b.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_H1_ClosedPointWeilPower_gen_local_linComb
import Theorems.hex_94.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_H1_finOrdExists_of_laws
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_82.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_weightIndep
import Theorems.hex_fe.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_exists_isPullSec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_degenerationData_uniformisation_unconditional : AllSet fun {V} _ _ _ {A} {G} _ _ s => ∃ (D : DegData V (IsLocalRing.maximalIdeal V)) (U : Unif (IsLocalRing.maximalIdeal V) D A G), U.LG = s.P.L ∧ U.gen = s.gen ∧ HEq U.cubG s.P.c := by
  first | exact @GlobalTheory.UU.exists_degData_unif_unconditional | exact GlobalTheory.UU.exists_degData_unif_unconditional | (intros; apply GlobalTheory.UU.exists_degData_unif_unconditional <;> assumption)
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
namespace GlobalTheory.UU
theorem exists_pelUnif_of_cdvr_unconditional :
    ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Host E) (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], CDVR V → ∀ (t : SAB H (Sp V)) (A : PolAV (Sp (FractionRing V))) (gen : (Over.pullback (jK V)).obj t.G ≅ A.A), IsMonHom gen.hom → (∃ w : LB.Iso (A.L.pull gen.hom.left) (t.PP.L.pull (pullback.fst t.G.hom (jK V))), w.IsGen) → (∃ S : SplitExt (Sp (IsLocalRing.ResidueField V)), S.IsGt ((Over.pullback (spMap (IsLocalRing.residue V))).obj t.G)) → ∃ P : PELUnif (maximalIdeal V) t, P.A = A ∧ HEq P.U.gen gen ∧ P.TorsionIso :=
  GlobalTheory.T.exists_linearUniformisation_of_complete_dvr GlobalTheory.T.exists_degenerationData_uniformisation_unconditional GlobalTheory.T.all_six_abelian_scheme_laws_hold.1 GlobalTheory.T.all_six_abelian_scheme_laws_hold.2.1 GlobalTheory.T.all_six_abelian_scheme_laws_hold.2.2.1
    GlobalTheory.T.all_six_abelian_scheme_laws_hold.2.2.2.1 GlobalTheory.T.all_six_abelian_scheme_laws_hold.2.2.2.2.1
    GlobalTheory.twistBaseChange_and_valuation_statements.2.1
    GlobalTheory.twistBaseChange_and_valuation_statements.2.2.1
    GlobalTheory.twistBaseChange_and_valuation_statements.2.2.2.1
    GlobalTheory.twistBaseChange_and_valuation_statements.2.2.2.2
end GlobalTheory.UU
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_pel_uniformisation_complete_dvr : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Host E) (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], CDVR V → ∀ (t : SAB H (Sp V)) (A : PolAV (Sp (FractionRing V))) (gen : (Over.pullback (jK V)).obj t.G ≅ A.A), IsMonHom gen.hom → (∃ w : LB.Iso (A.L.pull gen.hom.left) (t.PP.L.pull (pullback.fst t.G.hom (jK V))), w.IsGen) → (∃ S : SplitExt (Sp (IsLocalRing.ResidueField V)), S.IsGt ((Over.pullback (spMap (IsLocalRing.residue V))).obj t.G)) → ∃ P : PELUnif (maximalIdeal V) t, P.A = A ∧ HEq P.U.gen gen ∧ P.TorsionIso := by
  first | exact @GlobalTheory.UU.exists_pelUnif_of_cdvr_unconditional | exact GlobalTheory.UU.exists_pelUnif_of_cdvr_unconditional | (intros; apply GlobalTheory.UU.exists_pelUnif_of_cdvr_unconditional <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
namespace GlobalTheory.UnifAfterExt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem isOpen_and_uniformised (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [hz : CharZero W]
    (hc : IsAdicComplete (maximalIdeal W) W) (t : SAB H (Sp W)) (hp : GlobalTheory.LN.PolAt t (jK W))
    (hS : ∃ S : SplitExt (Sp (ResidueField W)), S.IsGt ((Over.pullback (spMap (residue W))).obj t.G)) :
    IsOpen (abLocus t.G) ∧ UniformisationConclusion t (abLocus t.G) := by
  obtain ⟨L₁, L₂, L₃, L₄, L₅⟩ := GlobalTheory.firstFiveLaws
  have hW : GlobalTheory.LN.CDvr W := ⟨inferInstance, hc, hz⟩
  have hadm : GlobalTheory.LN.admitted W (maximalIdeal W) := by
    refine ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, hc, hz, inferInstance, ?_⟩
    letI := Ideal.Quotient.field (maximalIdeal W)
    infer_instance
  have ho := isOpen_of_range_generic_subset W _ (abLocusOne _ _ t.semi _ _ hp.1)
  obtain ⟨A, -, gen, hg, hw, -⟩ := GlobalTheory.LN.exists_polAV_of_polAt L₁ L₂ E H W t hp
  obtain ⟨P, -, -, hP⟩ := GlobalTheory.T.exists_pel_uniformisation_complete_dvr E H W hW t A gen hg hw hS
  exact ⟨ho, P, GlobalTheory.psiUnitOn_abLocus_pel L₁ L₂ L₃ L₄ L₅ E H W _ hadm t P hP ho, hP⟩
end GlobalTheory.UnifAfterExt
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GoodThetaBound
section Parts
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PlaceInt GlobalTheory.GoodPts
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem unif_of_splitModel {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} (I : IntData Xo c T io y.1)
    (hS : PullbackSections.SplitModel I) : ∃ P : PELUnif (IsLocalRing.maximalIdeal T.V) I.G, P.TorsionIso := by
  have hprop : IsProper I.t'.G.hom := MorphismProperty.of_isPullback (P := @IsProper) I.m1.cart.1 Xo.univ.proper
  obtain ⟨j, -⟩ := GlobalTheory.semiAbelian_model_determined_by_generic_fibre E H T.V inferInstance I.G I.G I.t' hprop I.m2 I.m2
  have hp := GlobalTheory.UnifAfterExt.polAt_of_sabMap j I.m2 I.m1 Xo.univ.proper Xo.univ.ample Xo.univ.ktriv (jK T.V) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨-, P, -, hP⟩ := GlobalTheory.UnifAfterExt.isOpen_and_uniformised T.V inferInstance I.G hp hS
  exact ⟨P, hP⟩
end Parts
end GlobalTheory.GoodThetaBound
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
theorem GlobalTheory.IntChartTrunc.intChart_frTrunc_exists : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io), ∃ C : IntegralChartA3 Xo c T io y, FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT :=
  fun E _ _ _ H Dw l Xo c _ hstar T io y =>
    GlobalTheory.IntChartTrunc.exists_intChart_frTrunc GlobalTheory.T.integral_charts_complete_dvr E H Dw l Xo c hstar (GlobalTheory.T.integralChart_transport_to_framedPoint E H Dw l Xo c) T io y
end
end
section
noncomputable section
namespace GlobalTheory.ThetaBound.Prep
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
theorem exists_local_restrict (T T' : CDVR) (iT : T.Fr →+* T'.Fr) (e : ℕ) (he : 0 < e)
    (hv : ∀ a : T.Fr, vV T'.V (iT a) = (e : ℤ) * vV T.V a) :
    ∃ φ : T.V →+* T'.V, (algebraMap T'.V T'.Fr).comp φ = iT.comp (algebraMap T.V T.Fr) ∧ IsLocalHom φ := by
  have inj := IsFractionRing.injective T'.V T'.Fr
  have hm : ∀ a : T.V, ∃ b, algebraMap T'.V T'.Fr b = iT (algebraMap T.V T.Fr a) := fun a =>
    Formalism.L2.PjFree.mem_range_of_vV_nonneg (by
      rw [hv]; exact mul_nonneg (by exact_mod_cast he.le) (vV_nonneg T a))
  choose f hf using hm
  let φ : T.V →+* T'.V :=
    { toFun := f
      map_one' := inj (by simp [hf])
      map_mul' := fun a b => inj (by simp [hf])
      map_zero' := inj (by simp [hf])
      map_add' := fun a b => inj (by simp [hf]) }
  refine ⟨φ, RingHom.ext hf, ⟨fun a ha => ?_⟩⟩
  obtain ⟨w, hw⟩ := ha.exists_right_inv
  have h1 : iT (algebraMap T.V T.Fr a) * algebraMap T'.V T'.Fr w = 1 := by
    rw [← hf, ← map_mul]; exact (congrArg _ hw).trans (map_one _)
  have h0 : algebraMap T.V T.Fr a ≠ 0 := fun h => by simp [h] at h1
  have h2 : iT (algebraMap T.V T.Fr a)⁻¹ = algebraMap T'.V T'.Fr w := by
    rw [map_inv₀]; exact (eq_inv_of_mul_eq_one_right h1).symm
  have h3 := vV_nonneg T' w
  rw [← h2, hv] at h3
  have h4 : 0 ≤ vV T.V (algebraMap T.V T.Fr a)⁻¹ :=
    le_of_mul_le_mul_left (by simpa using h3) (by exact_mod_cast he : (0 : ℤ) < e)
  obtain ⟨b, hb⟩ := Formalism.L2.PjFree.mem_range_of_vV_nonneg h4
  refine IsUnit.of_mul_eq_one b (IsFractionRing.injective T.V T.Fr ?_)
  rw [map_mul, hb, mul_inv_cancel₀ h0, map_one]
end GlobalTheory.ThetaBound.Prep
end
end
section
noncomputable section
namespace GlobalTheory.ThetaBound.Prep
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
theorem split_of_pullback {V V' : Type} [CommRing V] [IsDomain V] [IsLocalRing V] [CommRing V'] [IsLocalRing V']
    (φ : V →+* V') [IsLocalHom φ] {D : DegData V (maximalIdeal V)} {A : PolAV (Sp (FractionRing V))}
    {G : Over (Sp V)} [GrpObj G] [IsCommMonObj G] (U : UnifPre (maximalIdeal V) D A G)
    {G' : Over (Sp V')} [GrpObj G'] {ψ : G'.left ⟶ G.left} (h : IsGrpPullback G' G (spMap φ) ψ) :
    ∃ S : SplitExt (Sp (ResidueField V')), S.IsGt ((Over.pullback (spMap (residue V'))).obj G') := by
  obtain ⟨E₀, -, -, -, -, ⟨d⟩⟩ := GlobalTheory.gtCoord_isGt V _ D.toPre 0 G ⟨U.gt 0⟩
  let g : V ⧸ (maximalIdeal V) ^ (0 + 1) →+* ResidueField V' :=
    (ResidueField.map φ).comp (Ideal.Quotient.factor (Ideal.pow_le_self (by norm_num)))
  have hr : spMap g ≫ thick V (maximalIdeal V) 0 = spMap (residue V') ≫ spMap φ := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  obtain ⟨j, hj, -⟩ := grpPullback_iso (((isGrpPullback_pullback (thickObj V (maximalIdeal V) 0 G)
    (spMap g)).comp (isGrpPullback_pullback G (thick V (maximalIdeal V) 0))).congr hr rfl)
    ((isGrpPullback_pullback G' (spMap (residue V'))).comp h)
  exact ⟨_, isGt_of_iso j (GtBaseChange.isGt_extBC (spMap g) E₀ _ d)⟩
end GlobalTheory.ThetaBound.Prep
end
end
section
noncomputable section
namespace GlobalTheory.ThetaBound.Prep
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
theorem exists_good_chart_ext : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ (T' : CDVR) (iT : T.Fr →+* T'.Fr) (e : ℕ) (y' : IntFr Xo c T' (iT.comp io)), IsExt y iT e y' → ∃ C' : IntegralChartA3 Xo c T' (iT.comp io) y', Good3 C' := by
  intro E _ _ _ H Dw l Xo c _ hstar T io y C hC T' iT e y' hy
  obtain ⟨-, P, -⟩ := hC
  obtain ⟨he, hv, ψ, hψ, hx, -⟩ := hy
  have hx' : xOf y' = spMap iT ≫ xOf y := hx.trans (congrArg (fun r => spMap r ≫ xOf y) hψ)
  obtain ⟨C', hC'⟩ := GlobalTheory.IntChartTrunc.intChart_frTrunc_exists E H Dw l Xo c hstar T' (iT.comp io) y'
  refine ⟨C', hC', ?_⟩
  obtain ⟨φ, hφ, hloc⟩ := exists_local_restrict T T' iT e he hv
  have hsq : spMap iT ≫ spMap (algebraMap T.V T.Fr) = spMap (algebraMap T'.V T'.Fr) ≫ spMap φ := by
    rw [← spMap_comp, ← spMap_comp, hφ]
  have tr : ∀ {S S' : Scheme.{0}} {s : SAB H S} {s' : SAB H S'} {f g : S' ⟶ S}, f = g → SABMap s' s f →
      Nonempty (SABMap s' s g) := by
    intro S S' s s' f g h m
    subst h
    exact ⟨m⟩
  obtain ⟨G₂, ⟨m⟩⟩ : ∃ G₂ : SAB H (Sp T'.V), Nonempty (SABMap G₂ C.I.G (spMap φ)) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.CubePf.cubePull (spMap φ) C.I.G
    exact ⟨_, ⟨m⟩⟩
  obtain ⟨t₂, ⟨p⟩⟩ : ∃ t₂ : SAB H (Sp T'.Fr), Nonempty (SABMap t₂ C.I.t' (spMap iT)) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.CubePf.cubePull (spMap iT) C.I.t'
    exact ⟨_, ⟨m⟩⟩
  obtain ⟨a₁, -⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ C.I.m1 p
  obtain ⟨n₁⟩ := tr hx'.symm a₁
  obtain ⟨a₂, -⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ C.I.m2 p
  obtain ⟨b₂⟩ := tr hsq a₂
  obtain ⟨n₂, -⟩ := sabCancel pullCubCancel E H _ _ _ _ _ _ _ _ m b₂
  obtain ⟨-, n, -⟩ := sab_extensions_iso E H Dw l Xo T'.V T'.Fr (xOf y') C'.I.G G₂ C'.I.t' t₂ C'.I.m1 C'.I.m2 n₁ n₂
  obtain ⟨a₃, -⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ m n
  obtain ⟨k⟩ := tr (Category.id_comp _) a₃
  have hp := GlobalTheory.UnifAfterExt.polAt_of_sabMap k C.I.m2 C.I.m1 Xo.univ.proper Xo.univ.ample Xo.univ.ktriv
    (jK T'.V) (spMap iT) hsq.symm
  obtain ⟨-, P', -, hP'⟩ := GlobalTheory.UnifAfterExt.isOpen_and_uniformised T'.V inferInstance C'.I.G hp
    (split_of_pullback φ P.U.toUnifPre k.cart)
  exact ⟨P', hP'⟩
end GlobalTheory.ThetaBound.Prep
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaBound.Ext
section Sections
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AbLaw GlobalTheory.AbLaw.PerfOfModel
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {Y Y' : Scheme.{0}}
  {f : Y ⟶ Spec (CommRingCat.of R)} {f' : Y' ⟶ Spec (CommRingCat.of R')} {π : Y' ⟶ Y} {M : LB Y}
open Geo.Tor Formalism.L2.Pj
theorem existsUnique_mul_of_isoMaps {L' : LB Y'} (hM : M.IsLB) (hL' : L'.IsLB) {w : LB.Iso L' (M.pull π)}
    (hw : w.IsGen) (θ' : LB.Sec L') (θ : LB.Sec (M.pull π)) (h : IsoMaps w θ' θ)
    (hθ : ∀ σ : LB.Sec (M.pull π), ∃! a : R', ∀ i, σ.f i = constFn f' _ a * θ.f i) (σ' : LB.Sec L') :
    ∃! a : R', ∀ i, σ'.f i = constFn f' _ a * θ'.f i := by
  classical
  have unitCancel1 : ∀ {S : Type} [CommRing S] (u : Sˣ) (c a b x y : S), x = c * y → y = ↑u * b →
      x = ↑u * a → a = c * b := by
    intro S _ u c a b x y h1 h2 h3
    calc a = ↑u⁻¹ * (↑u * a) := (Units.inv_mul_cancel_left u a).symm
      _ = ↑u⁻¹ * (c * (↑u * b)) := by rw [← h3, h1, h2]
      _ = c * b := by rw [mul_left_comm, Units.inv_mul_cancel_left]
  have unitCancel2 : ∀ {S : Type} [CommRing S] (u : Sˣ) (c a b x y : S), a = c * b → y = ↑u * b →
      x = ↑u * a → x = c * y := by
    intro S _ u c a b x y h1 h2 h3
    rw [h3, h1, h2, mul_left_comm]
  have hMp : (M.pull π).IsLB := ReciprocityTheory.ChartRestriction.G.Geo.Tor.pull_isLB hM π
  obtain ⟨w', hw', hinv⟩ := GlobalTheory.GenericSectionBasis.exists_inv_iso w hw
  set σ : LB.Sec (M.pull π) := ReciprocityTheory.ChartRestriction.G.DVR.secOfIso σ' hw' hMp hL' with hσdef
  have hrel : ∀ (y : Y') (J : (M.pull π).ι) (k : L'.ι), y ∈ (M.pull π).U J → y ∈ L'.U k →
      ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs (𝟙 Y') y _ (σ.f J) =
          (ReciprocityTheory.ChartRestriction.G.Geo.Tor.gw w (𝟙 Y') y (J PUnit.unit) k).val *
            ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs (𝟙 Y') y _ (σ'.f k) ∧
        ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs (𝟙 Y') y _ (θ.f J) =
          (ReciprocityTheory.ChartRestriction.G.Geo.Tor.gw w (𝟙 Y') y (J PUnit.unit) k).val *
            ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs (𝟙 Y') y _ (θ'.f k) := by
    intro y J k hJ hk
    constructor
    · have hs := GlobalTheory.GenericGenerated.gs_secOfIso w' σ' hw' hMp hL' J k (𝟙 Y') y
        (TopologicalSpace.Opens.mem_inf.2 ⟨hJ, hk⟩)
      rw [hinv Y' (𝟙 Y') y k J (TopologicalSpace.Opens.mem_inf.2 ⟨hk, hJ⟩), inv_inv] at hs
      exact hs
    · exact (GlobalTheory.ArcQ.FrUniq.isoMaps_iff w θ' θ).mp h Y' (𝟙 Y') y (J PUnit.unit) k
        ((ReciprocityTheory.ChartRestriction.G.Geo.Tor.mem_pull).mp hJ) hk
  obtain ⟨a, ha, huniq⟩ := hθ σ
  have haP := (ReciprocityTheory.ChartRestriction.G.Geo.Tor.sec_eq_iff f' σ θ a).mp ha
  refine ⟨a, ?_, ?_⟩
  · refine (ReciprocityTheory.ChartRestriction.G.Geo.Tor.sec_eq_iff f' σ' θ' a).mpr ?_
    intro k y hk
    obtain ⟨j, hj⟩ := ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_chart hM (π y)
    have hJ : y ∈ (M.pull π).U (fun _ => j) := (ReciprocityTheory.ChartRestriction.G.Geo.Tor.mem_pull).mpr hj
    obtain ⟨h3, h2⟩ := hrel y (fun _ => j) k hJ hk
    exact unitCancel1 _ _ _ _ _ _ (haP (fun _ => j) y hJ) h2 h3
  · intro b hb
    have hbP := (ReciprocityTheory.ChartRestriction.G.Geo.Tor.sec_eq_iff f' σ' θ' b).mp hb
    apply huniq
    refine (ReciprocityTheory.ChartRestriction.G.Geo.Tor.sec_eq_iff f' σ θ b).mpr ?_
    intro J y hJ
    obtain ⟨k, hk⟩ := ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_chart hL' y
    obtain ⟨h3, h2⟩ := hrel y J k hJ hk
    exact unitCancel2 _ _ _ _ _ _ (hbP k y hk) h2 h3
end Sections
end GlobalTheory.ThetaBound.Ext
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
namespace GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace SecOnR
variable (f : X ⟶ Spec (CommRingCat.of R)) {M : LB X} {V W : X.Opens}
section BaseChange
variable {f} [Algebra R R'] {f' : X' ⟶ Spec (CommRingCat.of R')} {π : X' ⟶ X}
end BaseChange
end SecOnR
end GlobalTheory.AbLaw
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AbLaw.CechOne
open SecOn
variable {X : Scheme.{0}} {R : Type} [CommRing R]
variable {M : LB X}
end GlobalTheory.AbLaw.CechOne
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AbLaw.CechOne
open SecOn
variable {X : Scheme.{0}} {R : Type} [CommRing R]
variable {M : LB X}
section Cube
variable {κ : Type} (D : κ → X.Opens)
end Cube
end GlobalTheory.AbLaw.CechOne
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AbLaw.CechOne
open SecOn
variable {X : Scheme.{0}} {R : Type} [CommRing R]
variable {M : LB X}
section Cube
variable {κ : Type} (D : κ → X.Opens)
end Cube
end GlobalTheory.AbLaw.CechOne
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AbLaw.CechOne
open SecOn
variable {X : Scheme.{0}} {R : Type} [CommRing R]
variable {M : LB X}
section Cube
variable {κ : Type} (D : κ → X.Opens)
variable [LinearOrder κ]
end Cube
end GlobalTheory.AbLaw.CechOne
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory
namespace LB
variable {X Y : Scheme.{0}}
variable (L : LB X)
variable {L}
end LB
end GlobalTheory
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace SecOn
open GlobalTheory.LB
variable {L M H : LB X} {V W : X.Opens}
end SecOn
end GlobalTheory.AbLaw
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
section Cech
variable {κ : Type} (f : X ⟶ Spec (CommRingCat.of R)) {L : LB X} (M : LB X) (D : κ → X.Opens)
end Cech
end GlobalTheory.AbLaw
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AbLaw.CechOne
open SecOn
variable {X : Scheme.{0}} {R : Type} [CommRing R]
variable {M : LB X}
section Cube
variable {κ : Type} (D : κ → X.Opens)
variable [LinearOrder κ]
variable (f : X ⟶ Spec (CommRingCat.of R)) (M)
variable {D f M}
end Cube
end GlobalTheory.AbLaw.CechOne
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace SecOn
open GlobalTheory.LB
variable {L M H : LB X} {V W : X.Opens}
end SecOn
end GlobalTheory.AbLaw
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AbLaw.CechOne
open SecOn
variable {X : Scheme.{0}} {R : Type} [CommRing R]
variable {M : LB X}
section Main
variable {κ : Type} [LinearOrder κ] (f : X ⟶ Spec (CommRingCat.of R)) (M) (D : κ → X.Opens)
variable {D}
end Main
end GlobalTheory.AbLaw.CechOne
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace SecOnR
variable (f : X ⟶ Spec (CommRingCat.of R)) {L M H : LB X} {V W : X.Opens}
variable {f}
variable (f)
end SecOnR
end GlobalTheory.AbLaw
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AbLaw.CechOne
open SecOn
variable {X : Scheme.{0}} {R : Type} [CommRing R]
variable {M : LB X}
section Main
variable {κ : Type} [LinearOrder κ] (f : X ⟶ Spec (CommRingCat.of R)) (M) (D : κ → X.Opens)
variable {D}
end Main
end GlobalTheory.AbLaw.CechOne
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
namespace GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace SecOnR
variable (f : X ⟶ Spec (CommRingCat.of R)) {M : LB X} {V W : X.Opens}
section BaseChange
variable {f} [Algebra R R'] {f' : X' ⟶ Spec (CommRingCat.of R')} {π : X' ⟶ X}
end BaseChange
end SecOnR
end GlobalTheory.AbLaw
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
section Cech
variable {κ : Type} (f : X ⟶ Spec (CommRingCat.of R)) {L : LB X} (M : LB X) (D : κ → X.Opens)
variable {M}
end Cech
end GlobalTheory.AbLaw
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaBound.Ext
section Sections
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AbLaw GlobalTheory.AbLaw.PerfOfModel
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {Y Y' : Scheme.{0}}
  {f : Y ⟶ Spec (CommRingCat.of R)} {f' : Y' ⟶ Spec (CommRingCat.of R')} {π : Y' ⟶ Y} {M : LB Y}
theorem baseChangeHom_top_bijective [Module.Flat R R'] [CompactSpace Y] [IsSeparated f] (hM : M.IsLB)
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Function.Bijective (SecOnR.baseChangeHom M H.w ⊤ ⊤ le_top) := by
  classical
  have e0 : (⊤ : Y'.Opens) ≤ π ⁻¹ᵁ ⊤ := le_top
  show Function.Bijective (SecOnR.baseChangeHom M H.w ⊤ ⊤ e0)
  have : IsSeparated (terminal.from Y) := by
    rw [← terminal.comp_from f]
    infer_instance
  obtain ⟨s, hs, hcov⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens (X := Y) (U := ⊤)).mp
    (by rw [TopologicalSpace.Opens.coe_top]; exact isCompact_univ)
  let t := hs.toFinset
  let D : Fin t.card → Y.Opens := fun k => ((t.equivFin.symm k : t) : Y.affineOpens)
  have hDa : ∀ k, IsAffineOpen (D k) := fun k => ((t.equivFin.symm k : t) : Y.affineOpens).2
  have hD : ∀ I : Finset (Fin t.card), I.Nonempty → IsAffineOpen (⨅ i ∈ I, D i) := fun I hI =>
    IsAffineOpen.biInf (I : Set (Fin t.card)) I.finite_toSet hI (fun k _ => hDa k)
  have hc : ⨆ k, D k = ⊤ := by
    refine top_unique ?_
    rw [hcov]
    refine iSup₂_le fun i hi => ?_
    have hit : i ∈ t := hs.mem_toFinset.mpr hi
    refine le_trans (le_of_eq ?_) (le_iSup D (t.equivFin ⟨i, hit⟩))
    simp [D]
  have hc' : ⨆ k, π ⁻¹ᵁ D k = ⊤ := iSup_preimage π hc
  let toC := CechOne.toCech M f D (fun _ => le_top)
  let toC' := CechOne.toCech (M.pull π) f' (fun k => π ⁻¹ᵁ D k) (fun _ => le_top)
  have hinj' : Function.Injective toC' :=
    CechOne.toCech_injective (M.pull π) f' (D := fun k => π ⁻¹ᵁ D k) (fun _ => le_top) hc'.ge
  have hex' : Function.Exact toC' ((cechLB f' (M.pull π) fun k => π ⁻¹ᵁ D k).d 0 1).hom :=
    CechOne.exact_toCech (M.pull π) f' (D := fun k => π ⁻¹ᵁ D k) (fun _ => le_top) hc'.ge
  have hflat : Function.Injective (toC.baseChange R') := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _
      (CechOne.toCech_injective M f (D := D) (fun _ => le_top) hc.ge)
  have hexR : Function.Exact (toC.baseChange R') (((cechLB f M D).d 0 1).hom.baseChange R') := by
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_exact R' (CechOne.exact_toCech M f (D := D) (fun _ => le_top) hc.ge)
  have compat : ∀ x, toC' (SecOnR.baseChangeHom M H.w ⊤ ⊤ e0 x) =
      termMap M D H.w 0 (toC.baseChange R' x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul c s0 =>
      funext u
      rw [LinearMap.baseChange_tmul, SecOnR.baseChangeHom_tmul]
      unfold termMap
      erw [secTermBaseChange_tmul, LinearMap.map_smul, Pi.smul_apply]
      erw [CechOne.toCech_apply (M.pull π) f' (fun k => π ⁻¹ᵁ D k) (fun _ => le_top) _ u le_top]
      erw [CechOne.toCech_apply M f D (fun _ => le_top) s0 u le_top]
      congr 1
      have h1 := SecOnR.baseChangeHom_restrict H.w (le_top : (⨅ i ∈ u.1, D i) ≤ ⊤)
        (le_top : (⨅ i ∈ u.1, π ⁻¹ᵁ D i) ≤ ⊤) e0 (preimage_biInf D π u.1).ge ((1 : R') ⊗ₜ s0)
      rw [LinearMap.baseChange_tmul, SecOnR.baseChangeHom_tmul, SecOnR.baseChangeHom_tmul, one_smul,
        one_smul] at h1
      have h2 := secCubeBaseChange_app_tmul M D H.w u.1 (1 : R') (SecOnR.restrict f M le_top s0)
      rw [one_smul] at h2
      erw [← h1, ← h2]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hbij := termMap_bijOn hM H hD
  constructor
  · intro x y hxy
    apply hflat
    have hx : toC.baseChange R' x ∈ LinearMap.ker (((cechLB f M D).d 0 1).hom.baseChange R') :=
      LinearMap.mem_ker.mpr (hexR.apply_apply_eq_zero x)
    have hy : toC.baseChange R' y ∈ LinearMap.ker (((cechLB f M D).d 0 1).hom.baseChange R') :=
      LinearMap.mem_ker.mpr (hexR.apply_apply_eq_zero y)
    exact hbij.injOn hx hy (by rw [← compat, ← compat, hxy])
  · intro z
    have hz : toC' z ∈ LinearMap.ker ((cechLB f' (M.pull π) fun k => π ⁻¹ᵁ D k).d 0 1).hom :=
      LinearMap.mem_ker.mpr (hex'.apply_apply_eq_zero z)
    obtain ⟨u, hu, hu'⟩ := hbij.surjOn hz
    obtain ⟨x, rfl⟩ := (hexR u).mp (LinearMap.mem_ker.mp hu)
    exact ⟨x, hinj' (by rw [compat, hu'])⟩
end Sections
end GlobalTheory.ThetaBound.Ext
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaBound.Ext
section Sections
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AbLaw GlobalTheory.AbLaw.PerfOfModel
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {Y Y' : Scheme.{0}}
  {f : Y ⟶ Spec (CommRingCat.of R)} {f' : Y' ⟶ Spec (CommRingCat.of R')} {π : Y' ⟶ Y} {M : LB Y}
theorem eq_smul_iff (x y : SecOnR f M ⊤) (a : R) : x = a • y ↔
    ∀ i, (SecOnR.topEquiv f M x).f i = cst f _ a * (SecOnR.topEquiv f M y).f i := by
  have key : ∀ i, (SecOnR.topEquiv f M (a • y)).f i = cst f (M.U i) a * (SecOnR.topEquiv f M y).f i := by
    intro i
    have hs : a • y = (cst f ⊤ a) • y := rfl
    rw [hs, LinearEquiv.map_smul, ← rs_cst f (le_top : M.U i ≤ ⊤)]
    rfl
  have hext : ∀ (σ τ : LB.Sec M), (∀ i, σ.f i = τ.f i) → σ = τ := by
    rintro ⟨σf, _⟩ ⟨τf, _⟩ hh
    have : σf = τf := funext hh
    subst this
    rfl
  constructor
  · rintro rfl i
    exact key i
  · intro h
    apply (SecOnR.topEquiv f M).injective
    exact hext _ _ (fun i => (h i).trans (key i).symm)
end Sections
end GlobalTheory.ThetaBound.Ext
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaBound.Ext
section Sections
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AbLaw GlobalTheory.AbLaw.PerfOfModel
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {Y Y' : Scheme.{0}}
  {f : Y ⟶ Spec (CommRingCat.of R)} {f' : Y' ⟶ Spec (CommRingCat.of R')} {π : Y' ⟶ Y} {M : LB Y}
theorem existsUnique_mul_pull [Module.Flat R R'] [CompactSpace Y] [IsSeparated f] (hM : M.IsLB)
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (θ : LB.Sec M)
    (hθ : ∀ σ : LB.Sec M, ∃! a : R, ∀ i, σ.f i = cst f _ a * θ.f i) (σ : LB.Sec (M.pull π)) :
    ∃! a : R', ∀ i, σ.f i = cst f' _ a * (Formalism.L2.Pj.thfPull M π θ).f i := by
  have e0 : (⊤ : Y'.Opens) ≤ π ⁻¹ᵁ ⊤ := le_top
  have hext : ∀ (σ τ : LB.Sec (M.pull π)), (∀ i, σ.f i = τ.f i) → σ = τ := by
    rintro ⟨σf, _⟩ ⟨τf, _⟩ hh
    have : σf = τf := funext hh
    subst this
    rfl
  have hK : SecOnR.topEquiv f' (M.pull π) (SecOnR.pull M H.w ⊤ ⊤ e0 ((SecOnR.topEquiv f M).symm θ)) =
      Formalism.L2.Pj.thfPull M π θ := by
    apply hext
    intro J
    unfold Formalism.L2.Pj.thfPull SecOnR.topEquiv SecOnR.of SecOn.topEquiv LB.globalEquiv SecOnR.pull
    simp only [LinearEquiv.trans_apply, LinearEquiv.coe_mk]
    change (Y'.presheaf.map (homOfLE _).op).hom ((Y'.presheaf.map (homOfLE _).op).hom
      ((π.appLE _ _ _).hom ((Y.presheaf.map (homOfLE _).op).hom (θ.f (J PUnit.unit))))) = _
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
    have gen : ∀ (U U' : Y.Opens) (V V₁ V₂ : Y'.Opens) (i : Opposite.op U' ⟶ Opposite.op U)
        (e : V ≤ π ⁻¹ᵁ U) (i2 : Opposite.op V ⟶ Opposite.op V₁) (i3 : Opposite.op V₁ ⟶ Opposite.op V₂)
        (e' : V₂ ≤ π ⁻¹ᵁ U'),
        Y.presheaf.map i ≫ π.appLE U V e ≫ Y'.presheaf.map i2 ≫ Y'.presheaf.map i3 = π.appLE U' V₂ e' := by
      intros
      rw [Scheme.Hom.appLE_map_assoc, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    exact congrArg (fun g : Γ(Y, M.U (J PUnit.unit)) ⟶ Γ(Y', (M.pull π).U J) => g.hom (θ.f (J PUnit.unit)))
      (gen _ _ _ _ _ _ _ _ _ _)
  have hB : Function.Bijective (SecOnR.baseChangeHom M H.w ⊤ ⊤ e0) := baseChangeHom_top_bijective hM H
  have hsec : Function.Bijective (LinearMap.toSpanSingleton R (SecOnR f M ⊤) ((SecOnR.topEquiv f M).symm θ)) := by
    constructor
    · intro a b hab
      simp only [LinearMap.toSpanSingleton_apply] at hab
      obtain ⟨c, -, hc⟩ := hθ (SecOnR.topEquiv f M (a • (SecOnR.topEquiv f M).symm θ))
      have ha := (eq_smul_iff (a • (SecOnR.topEquiv f M).symm θ) ((SecOnR.topEquiv f M).symm θ) a).mp rfl
      have hb := (eq_smul_iff (a • (SecOnR.topEquiv f M).symm θ) ((SecOnR.topEquiv f M).symm θ) b).mp hab
      rw [LinearEquiv.apply_symm_apply] at ha hb
      exact (hc a ha).trans (hc b hb).symm
    · intro s
      obtain ⟨a, ha, -⟩ := hθ (SecOnR.topEquiv f M s)
      refine ⟨a, ?_⟩
      rw [LinearMap.toSpanSingleton_apply]
      refine ((eq_smul_iff s ((SecOnR.topEquiv f M).symm θ) a).mpr ?_).symm
      rw [LinearEquiv.apply_symm_apply]
      exact ha
  let φL := LinearEquiv.ofBijective _ hsec
  let Φ : R' → SecOnR f' (M.pull π) ⊤ := fun c =>
    SecOnR.baseChangeHom M H.w ⊤ ⊤ e0 (LinearEquiv.lTensor R' φL ((TensorProduct.rid R R').symm c))
  have hΦ : Function.Bijective Φ :=
    hB.comp ((LinearEquiv.lTensor R' φL).bijective.comp (TensorProduct.rid R R').symm.bijective)
  have hΦc : ∀ c, Φ c = c • SecOnR.pull M H.w ⊤ ⊤ e0 ((SecOnR.topEquiv f M).symm θ) := by
    intro c
    simp only [Φ, TensorProduct.rid_symm_apply, LinearEquiv.lTensor_tmul, φL, LinearEquiv.ofBijective_apply,
      LinearMap.toSpanSingleton_apply, one_smul, SecOnR.baseChangeHom_tmul]
  have key : ∀ c : R', (SecOnR.topEquiv f' (M.pull π)).symm σ =
      c • SecOnR.pull M H.w ⊤ ⊤ e0 ((SecOnR.topEquiv f M).symm θ) ↔
      ∀ i, σ.f i = cst f' _ c * (Formalism.L2.Pj.thfPull M π θ).f i := by
    intro c
    rw [eq_smul_iff, LinearEquiv.apply_symm_apply, hK]
  obtain ⟨c, hc⟩ := hΦ.2 ((SecOnR.topEquiv f' (M.pull π)).symm σ)
  refine ⟨c, (key c).mp (by rw [← hc, hΦc]), fun c' hc' => hΦ.1 ?_⟩
  rw [hΦc, hΦc, ← (key c').mpr hc', ← hc, hΦc]
end Sections
end GlobalTheory.ThetaBound.Ext
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
namespace ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
variable {n : ℕ} {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G} (hx : IsUnivChart G n x)
include hx
end ReciprocityTheory.ChartRestriction.G.Chart
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
namespace ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
variable {n : ℕ} {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G} (hx : IsUnivChart G n x)
end ReciprocityTheory.ChartRestriction.G.Chart
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
namespace ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R]
variable {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
end ReciprocityTheory.ChartRestriction.G.Chart
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
namespace ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
variable {n : ℕ} {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G} (hx : IsUnivChart G n x)
end ReciprocityTheory.ChartRestriction.G.Chart
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
namespace ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
variable {n : ℕ} {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G} (hx : IsUnivChart G n x)
include hx
end ReciprocityTheory.ChartRestriction.G.Chart
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaBound.Ext
section Lie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.LieRel
open ReciprocityTheory.ChartRestriction.G.Chart (tvec tmap tvec_inj isTan_tvec univChartLoc tanBC_alg
  pushR pushR_left pushR_map tvec_tmap fB dualMapA pushR_inj)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
theorem exists_eigenbasis_pullback {V V' : Type} [CommRing V] [IsLocalRing V] [IsNoetherianRing V] [CommRing V']
    [Algebra V V'] [Module.Flat V V'] (G : Over (Sp V)) [GrpObj G] [Smooth G.hom] {O : Type} (act : O → (G ⟶ G))
    [∀ a, IsMonHom (act a)] (χ : O → V) {m : ℕ} (u : Fin m → (epsOver V V ⟶ G)) (ht : ∀ i, IsTan (u i))
    (he : ∀ i a, (u i ≫ act a).left = spMap (epsMul (χ a)) ≫ (u i).left)
    (hb : ∀ w : epsOver V V ⟶ G, IsTan w → (∀ a, (w ≫ act a).left = spMap (epsMul (χ a)) ≫ w.left) →
      ∃! c : Fin m → V, IsComb u c w) :
    ∃ u' : Fin m → (epsOver V' V' ⟶ (Over.pullback (fB V V')).obj G), (∀ i, IsTan (u' i)) ∧
      (∀ i a, (u' i ≫ (Over.pullback (fB V V')).map (act a)).left =
        spMap (epsMul (algebraMap V V' (χ a))) ≫ (u' i).left) ∧
      (∀ w : epsOver V' V' ⟶ (Over.pullback (fB V V')).obj G, IsTan w →
        (∀ a, (w ≫ (Over.pullback (fB V V')).map (act a)).left = spMap (epsMul (algebraMap V V' (χ a))) ≫ w.left) →
        ∃! c : Fin m → V', IsComb u' c w) ∧
      ∀ i, (u' i).left ≫ pullback.fst G.hom (fB V V') = spMap (dualMap (algebraMap V V')) ≫ (u i).left := by
  have isTan_iff : ∀ {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] (w : epsOver R R ⟶ G),
      ReciprocityTheory.ChartRestriction.G.Chart.IsTan w ↔ IsTan w := by
    intro R _ G _ w
    unfold ReciprocityTheory.ChartRestriction.G.Chart.IsTan IsTan
    constructor
    · intro h
      exact congrArg (fun q => Over.Hom.left q) h
    · intro h
      exact Over.OverMorphism.ext h
  have prod_tvec : ∀ {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {n : ℕ}
      {x : ∀ k : ℕ, ReciprocityTheory.ChartRestriction.G.Chart.sp (R₀ := R) (ReciprocityTheory.ChartRestriction.G.Chart.JetR R (Fin n) k) ⟶ G}
      (hx : ReciprocityTheory.ChartRestriction.G.Chart.IsUnivChart G n x) {m : ℕ} (c : Fin m → R) (b : Fin m → Fin n → R),
      (List.ofFn fun i => tvec (x := x) (c i • b i)).prod = tvec (x := x) (∑ i, c i • b i) := by
    intro R _ G _ n x hx m c b
    obtain ⟨h, hh⟩ := ReciprocityTheory.ChartRestriction.G.Chart.list_prod_tan' hx (fun i => tvec (x := x) (c i • b i))
      (fun i => isTan_tvec hx _)
    calc (List.ofFn fun i => tvec (x := x) (c i • b i)).prod
        = tvec (x := x) (ReciprocityTheory.ChartRestriction.G.Chart.tcoord hx _ h) := ReciprocityTheory.ChartRestriction.G.Chart.tcoord_spec hx _ h
      _ = tvec (x := x) (∑ i, c i • b i) := by
        rw [hh]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => ReciprocityTheory.ChartRestriction.G.Chart.tcoord_tvec hx _)
  have comb_iff : ∀ {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {n : ℕ}
      {x : ∀ k : ℕ, ReciprocityTheory.ChartRestriction.G.Chart.sp (R₀ := R) (ReciprocityTheory.ChartRestriction.G.Chart.JetR R (Fin n) k) ⟶ G}
      (hx : ReciprocityTheory.ChartRestriction.G.Chart.IsUnivChart G n x) {m : ℕ} (b : Fin m → Fin n → R) (c : Fin m → R)
      (w : epsOver R R ⟶ G),
      IsComb (fun i => tvec (x := x) (b i)) c w ↔ w = tvec (x := x) (∑ i, c i • b i) := by
    intro R _ G _ n x hx m b c w
    have hs : ∀ i, tvec (x := x) (c i • b i) =
        ReciprocityTheory.ChartRestriction.G.Chart.spMap (ReciprocityTheory.ChartRestriction.G.Chart.scaleD (c i)) ≫ tvec (x := x) (b i) :=
      fun i => ReciprocityTheory.ChartRestriction.G.Chart.tvec_smul hx (c i) (b i)
    constructor
    · rintro ⟨u', hu', rfl⟩
      have e : u' = fun i => tvec (x := x) (c i • b i) := by
        funext i
        apply Over.OverMorphism.ext
        rw [hu' i, hs i]
        rfl
      subst e
      exact prod_tvec hx c b
    · intro hw
      refine ⟨fun i => tvec (x := x) (c i • b i), fun i => ?_, ?_⟩
      · dsimp only
        rw [hs i]
        rfl
      · rw [hw, prod_tvec hx c b]
  have eig_iff : ∀ {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {n : ℕ}
      {x : ∀ k : ℕ, ReciprocityTheory.ChartRestriction.G.Chart.sp (R₀ := R) (ReciprocityTheory.ChartRestriction.G.Chart.JetR R (Fin n) k) ⟶ G}
      (hx : ReciprocityTheory.ChartRestriction.G.Chart.IsUnivChart G n x) (f : G ⟶ G) [IsMonHom f] (c : Fin n → R) (s : R),
      (tvec (x := x) c ≫ f).left = spMap (epsMul s) ≫ (tvec (x := x) c).left ↔ tmap hx f c = s • c := by
    intro R _ G _ n x hx f _ c s
    rw [← ReciprocityTheory.ChartRestriction.G.Chart.tvec_eig_iff hx f c s]
    constructor
    · intro h
      exact Over.OverMorphism.ext h
    · intro h
      exact congrArg (fun q => Over.Hom.left q) h
  have vecMul_eq : ∀ {A S : Type} [CommRing A] [CommRing S] [Algebra A S] {d : ℕ}
      (L : (Fin d → A) →ₗ[A] (Fin d → A)) (T : (Fin d → S) →ₗ[S] (Fin d → S)),
      (∀ c, T (algebraMap A S ∘ c) = algebraMap A S ∘ L c) → ∀ (w : Fin d → S),
      w ᵥ* (Matrix.of fun i k => L (fun j => if i = j then 1 else 0) k).map (algebraMap A S) = T w := by
    intro A S _ _ _ d L T hT w
    rw [LinearMap.pi_apply_eq_sum_univ T w]
    funext k
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : (fun j => if i = j then (1 : S) else 0) = algebraMap A S ∘ (fun j => if i = j then (1 : A) else 0) := by
      funext j
      by_cases h : i = j <;> simp [h]
    rw [e, hT]
    rfl
  obtain ⟨d, x, hx⟩ := univChartLoc G
  obtain ⟨x', hx', hxx'⟩ := tanBC_alg (R' := V') G d x hx
  have htan : ∀ i, ReciprocityTheory.ChartRestriction.G.Chart.IsTan (u i) := fun i => (isTan_iff (u i)).2 (ht i)
  obtain ⟨b, hu⟩ : ∃ b : Fin m → Fin d → V, u = fun i => tvec (x := x) (b i) :=
    ⟨fun i => ReciprocityTheory.ChartRestriction.G.Chart.tcoord hx (u i) (htan i),
      funext fun i => ReciprocityTheory.ChartRestriction.G.Chart.tcoord_spec hx (u i) (htan i)⟩
  subst hu
  have hbe : ∀ i a, tmap hx (act a) (b i) = χ a • b i :=
    fun i a => (eig_iff hx (act a) (b i) (χ a)).1 (he i a)
  let M : O → Matrix (Fin d) (Fin d) V :=
    fun a => Matrix.of fun i k => tmap hx (act a) (fun j => if i = j then 1 else 0) k
  have hMV : ∀ a (w : Fin d → V), w ᵥ* (M a).map (algebraMap V V) = tmap hx (act a) w :=
    fun a w => vecMul_eq (tmap hx (act a)) (tmap hx (act a)) (fun c => by ext; simp) w
  have hM0 : ∀ a (w : Fin d → V), w ᵥ* M a = tmap hx (act a) w := by
    intro a w
    have e : (M a).map (algebraMap V V) = M a := by
      ext i k
      rfl
    rw [← e]
    exact hMV a w
  have key := (GlobalTheory.commonEigenvectors_flat_baseChange V O d m M χ).1 V b
    (fun k a => (hM0 a (b k)).trans (hbe k a))
    (fun w hw => by
      have hw' : ∀ a, tmap hx (act a) w = χ a • w := fun a => (hMV a w).symm.trans (hw a)
      obtain ⟨c, hc, huniq⟩ := hb (tvec (x := x) w) ((isTan_iff _).1 (isTan_tvec hx w))
        (fun a => (eig_iff hx (act a) w (χ a)).2 (hw' a))
      refine ⟨c, ?_, fun c' hc' => huniq c' ?_⟩
      · exact tvec_inj hx ((comb_iff hx b c _).1 hc)
      · exact (comb_iff hx b c' _).2 (congrArg (fun z => tvec (x := x) z) hc'))
  have hT : ∀ a c, tmap hx' ((Over.pullback (fB V V')).map (act a)) (algebraMap V V' ∘ c) =
      algebraMap V V' ∘ tmap hx (act a) c := by
    intro a c
    apply tvec_inj hx'
    rw [tvec_tmap hx' ((Over.pullback (fB V V')).map (act a))]
    apply pushR_inj G
    apply Over.OverMorphism.ext
    rw [pushR_map, Over.comp_left, pushR_left, pushR_left, hxx' c, hxx' (tmap hx (act a) c),
      tvec_tmap hx (act a) c, Over.comp_left, Category.assoc]
  have hbe' : ∀ i a, tmap hx' ((Over.pullback (fB V V')).map (act a)) (algebraMap V V' ∘ b i) =
      algebraMap V V' (χ a) • (algebraMap V V' ∘ b i) := by
    intro i a
    rw [hT, hbe i a]
    funext j
    simp
  refine ⟨fun i => tvec (x := x') (algebraMap V V' ∘ b i), fun i => (isTan_iff _).1 (isTan_tvec hx' _),
    fun i a => (eig_iff hx' _ _ _).2 (hbe' i a), ?_, fun i => hxx' (b i)⟩
  intro w hw hwe
  have hwc := (isTan_iff w).2 hw
  obtain ⟨c', rfl⟩ : ∃ c', w = tvec (x := x') c' := ⟨_, ReciprocityTheory.ChartRestriction.G.Chart.tcoord_spec hx' w hwc⟩
  have hce : ∀ a, tmap hx' ((Over.pullback (fB V V')).map (act a)) c' = algebraMap V V' (χ a) • c' :=
    fun a => (eig_iff hx' _ c' _).1 (hwe a)
  have hk := key V' c' (fun a => (vecMul_eq (tmap hx (act a))
    (tmap hx' ((Over.pullback (fB V V')).map (act a))) (hT a) c').trans (hce a))
  refine (existsUnique_congr fun cf => ?_).2 hk
  rw [comb_iff hx' (fun i => algebraMap V V' ∘ b i) cf]
  constructor
  · intro h
    exact tvec_inj hx' h
  · intro h
    exact congrArg (fun z => tvec (x := x') z) h
end Lie
end GlobalTheory.ThetaBound.Ext
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaBound.Ext
section Main
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
open GlobalTheory.ArcQ GlobalTheory.Frames GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
theorem integral_of_frMap (T T' : CDVR) (io : c.F →+* T.Fr) (iT : T.Fr →+* T'.Fr) (φ : T.V →+* T'.V)
    (hφ : ∀ a, algebraMap T'.V T'.Fr (φ a) = iT (algebraMap T.V T.Fr a)) :
    letI := io.toAlgebra
    letI := (iT.comp io).toAlgebra
    ∀ (ψ : T.Fr →ₐ[c.F] T'.Fr) (y : FrPt Xo c T.Fr) (y' : FrPt Xo c T'.Fr), ψ.toRingHom = iT → FrMap ψ y y' →
      Integral T io y → Integral T' (iT.comp io) y' := by
  intro ψ y y' hψ hm hy
  letI : Algebra c.F T.Fr := io.toAlgebra
  letI : Algebra c.F T'.Fr := (iT.comp io).toAlgebra
  have isoSec : ∀ {X Y : Scheme.{0}} {L : LB X} {L' : LB Y} {F : Y ⟶ X} (w : LB.Iso L' (L.pull F))
      (hw : w.IsGen) (hA : L'.IsLB) (hB : (L.pull F).IsLB) (s : LB.Sec (L.pull F)),
      IsoMaps w (ReciprocityTheory.ChartRestriction.G.DVR.secOfIso s hw hA hB) s := by
    intro X Y L L' F w hw hA hB s i k
    have e := ReciprocityTheory.ChartRestriction.G.DVR.secOfIso_spec s hw hA hB k i
    have hV : (L.pull F).U i ⊓ L'.U k ≤ L'.U k ⊓ (L.pull F).U i := le_of_eq (inf_comm _ _)
    have e2 := congrArg (ReciprocityTheory.ChartRestriction.G.DVR.rs hV) e
    unfold ReciprocityTheory.ChartRestriction.G.DVR.isoCand at e2
    unfold ReciprocityTheory.ChartRestriction.G.Semi.res at e2
    unfold ReciprocityTheory.ChartRestriction.G.DVR.rs at e2
    have hcomp : ∀ {U V W : Y.Opens} (h1 : V ≤ U) (h2 : W ≤ V) (a : Γ(Y, U)),
        (Y.presheaf.map (homOfLE h2).op).hom ((Y.presheaf.map (homOfLE h1).op).hom a) =
          (Y.presheaf.map (homOfLE (h2.trans h1)).op).hom a := by
      intro U V W h1 h2 a
      change (Y.presheaf.map (homOfLE h1).op ≫ Y.presheaf.map (homOfLE h2).op).hom a = _
      rw [← Functor.map_comp]
      rfl
    have hid : ∀ {U : Y.Opens} (h : U ≤ U) (a : Γ(Y, U)), (Y.presheaf.map (homOfLE h).op).hom a = a := by
      intro U h a
      change (Y.presheaf.map (𝟙 (Opposite.op U))).hom a = a
      rw [CategoryTheory.Functor.map_id]
      rfl
    simp only [map_mul, Units.coe_map_inv, MonoidHom.coe_coe, hcomp] at e2
    erw [hid] at e2
    rw [e2]
    exact (Units.mul_inv_cancel_left (w.s (i, k)) _).symm
  obtain ⟨G, t', m1, m2, ⟨ub, htan, heig, hbas, hlift⟩, θ, hθ, htie⟩ := hy
  have hsq : (algebraMap T'.V T'.Fr).comp φ = iT.comp (algebraMap T.V T.Fr) := RingHom.ext hφ
  have hsqS : spMap (algebraMap T'.V T'.Fr) ≫ spMap φ = spMap iT ≫ spMap (algebraMap T.V T.Fr) := by
    rw [GlobalTheory.FramedBaseChange.spMap_spMap, GlobalTheory.FramedBaseChange.spMap_spMap, hsq]
  have hcast : ∀ {S' S : Scheme.{0}} {t₁ : SAB H S'} {t₂ : SAB H S} {f g : S' ⟶ S} (h : f = g) (m : SABMap t₁ t₂ f),
      ∃ m' : SABMap t₁ t₂ g, m'.φ = m.φ := by
    intro S' S t₁ t₂ f g h m
    subst h
    exact ⟨m, rfl⟩
  obtain ⟨PP', cub', sym', adj', prim', n2, hn2⟩ := sabPull Out.CubePf.cubePull (spMap φ) G
  let G' := (fun {t : SAB H (Sp T'.V)} (_ : SABMap t G (spMap φ)) => t) n2
  obtain ⟨PP'', cub'', sym'', adj'', prim'', m2', hm2'⟩ :=
    sabPull Out.CubePf.cubePull (spMap (algebraMap T'.V T'.Fr)) G'
  let t'' := (fun {t : SAB H (Sp T'.Fr)} (_ : SABMap t G' (spMap (algebraMap T'.V T'.Fr))) => t) m2'
  obtain ⟨k, hk⟩ := sabComp pullCubComp E H _ _ _ G G' t'' (spMap φ) (spMap (algebraMap T'.V T'.Fr)) n2 m2'
  obtain ⟨k', hk'⟩ := hcast hsqS k
  obtain ⟨n, hn⟩ := sabCancel pullCubCancel E H _ _ _ G t' t'' (spMap (algebraMap T.V T.Fr)) (spMap iT) m2 k'
  have hx' : spMap iT ≫ y.x = y'.x := by rw [hm.1, hψ]
  obtain ⟨m1c, hm1c⟩ := sabComp pullCubComp E H _ _ _ Xo.univ.t t' t'' y.x (spMap iT) m1 n
  obtain ⟨m1', hm1'⟩ := hcast hx' m1c
  have hφinj : Function.Injective φ := by
    intro a b h
    apply IsFractionRing.injective T.V T.Fr
    apply iT.injective
    rw [← hφ, ← hφ, h]
  letI : Algebra T.V T'.V := φ.toAlgebra
  haveI : Module.IsTorsionFree T.V T'.V := ⟨fun r hr a b hab => by
    have hr0 : φ r ≠ 0 := fun h0 => hr.ne_zero (hφinj (by rw [h0, map_zero]))
    exact mul_left_cancel₀ hr0 hab⟩
  haveI : Module.Flat T.V T'.V := inferInstance
  obtain ⟨_, hsm, hsep, hqc, -, -⟩ := G.semi
  have hχ : ∀ (τ : E →+* ℂ) (a : 𝓞 E), ∃ z : T.V, algebraMap T.V T.Fr z = io (embK c τ a) :=
    fun τ a => int_val (c := c) T io τ a
  choose χ hχ using hχ
  haveI : ∀ a, IsMonHom (G.act.act a) := G.act.hom
  have hLie := fun τ => exists_eigenbasis_pullback (V' := T'.V) G.G (fun a => G.act.act a) (χ τ) (ub τ) (htan τ)
    (fun i a => heig τ i a (χ τ a) (hχ τ a))
    (fun w hw he => hbas τ w hw (fun a z hz => by
      have hz' : z = χ τ a := IsFractionRing.injective T.V T.Fr (by rw [hz, hχ])
      rw [hz']
      exact he a))
  choose ub' htan' heig' hbas' hpr' using hLie
  have hpr'' : ∀ τ i, (ub' τ i).left ≫ pullback.fst G.G.hom (spMap φ) = spMap (dualMap φ) ≫ (ub τ i).left :=
    hpr'
  have hmono : Mono (spMap (algebraMap T.V T.Fr)) := by
    haveI : Epi (CommRingCat.ofHom (algebraMap T.V T.Fr)) := IsLocalization.epi (nonZeroDivisors T.V) T.Fr
    exact Scheme.Spec.map_mono (CommRingCat.ofHom (algebraMap T.V T.Fr)).op
  have hlift' : ∀ τ i, ∃ u'' : Sp (DualNumber T'.Fr) ⟶ t''.G.left, u'' ≫ m1'.φ = y'.u τ i ∧
      u'' ≫ m2'.φ = spMap (dualMap (algebraMap T'.V T'.Fr)) ≫ (ub' τ i).left := by
    intro τ i
    obtain ⟨u0, hu1, hu2⟩ := hlift τ i
    have hw : (spMap (dualMap (algebraMap T'.V T'.Fr)) ≫ (ub' τ i).left) ≫ G'.G.hom =
        spMap (algebraMap T'.Fr (DualNumber T'.Fr)) ≫ spMap (algebraMap T'.V T'.Fr) := by
      rw [Category.assoc, Over.w (ub' τ i), GlobalTheory.Reg.ChartInhab.eps_hom, GlobalTheory.ArcQ.FrBC.dual_alg]
    have hb0 : u0 ≫ t'.G.hom = spMap (algebraMap T.Fr (DualNumber T.Fr)) := by
      apply (cancel_mono (spMap (algebraMap T.V T.Fr))).1
      rw [Category.assoc, ← m2.cart.1.w, ← Category.assoc, hu2, Category.assoc, Over.w (ub τ i),
        GlobalTheory.Reg.ChartInhab.eps_hom, GlobalTheory.ArcQ.FrBC.dual_alg]
    have hkey : m2'.cart.1.lift _ _ hw ≫ n.φ = spMap (dualMap iT) ≫ u0 := by
      apply m2.cart.1.hom_ext
      · rw [Category.assoc, ← hn, hk', hk, ← Category.assoc, m2'.cart.1.lift_fst, Category.assoc, hn2,
          hpr'' τ i, Category.assoc, hu2, ← Category.assoc, ← Category.assoc, ← GlobalTheory.ArcQ.FrBC.dual_comp,
          ← GlobalTheory.ArcQ.FrBC.dual_comp, hsq]
      · rw [Category.assoc, n.cart.1.w, ← Category.assoc, m2'.cart.1.lift_snd, Category.assoc, hb0,
          GlobalTheory.ArcQ.FrBC.dual_alg]
    refine ⟨m2'.cart.1.lift _ _ hw, ?_, m2'.cart.1.lift_fst _ _ _⟩
    rw [hm1', hm1c, ← Category.assoc, hkey, Category.assoc, hu1, hm.2.1 τ i, hψ]
  unfold Integral
  refine ⟨G', t'', m1', m2', ⟨ub', htan', fun τ i a z hz => ?_, fun τ w hw he => ?_, hlift'⟩, ?_⟩
  · have hz' : z = φ (χ τ a) := IsFractionRing.injective T'.V T'.Fr (by rw [hz, hφ, hχ]; rfl)
    rw [hz']
    exact heig' τ i a
  · exact hbas' τ w hw (fun a => he a (φ (χ τ a)) (by rw [hφ, hχ]; rfl))
  · obtain ⟨wn, hwn⟩ := GlobalTheory.Reg.ChartInhab.exists_rigIso n2
    letI : GrpObj ((Over.pullback (spMap φ)).obj G.G) := G'.grp
    have hAlb := G'.PP.isLB
    have hBlb := pull_isLB G.PP.isLB n2.φ
    let θ' := ReciprocityTheory.ChartRestriction.G.DVR.secOfIso (thfPull G.PP.L n2.φ θ) hwn.1 hAlb hBlb
    have hiso : IsoMaps wn θ' (thfPull G.PP.L n2.φ θ) := isoSec wn hwn.1 hAlb hBlb _
    have hT : GlobalTheory.ArcQ.FrUniq.Comparison₂ m1 m2 θ y.s := (GlobalTheory.ArcQ.FrUniq.tie_iff m1 m2 θ y.s).1 htie
    obtain ⟨-, -, pm, hps, hpb, hpm⟩ := hm
    have hT' : GlobalTheory.ArcQ.FrUniq.Comparison₂ m1' k' θ y'.s := by
      refine GlobalTheory.ArcQ.FrUniq.tie_pull m1 m2 θ y.s n m1' k' hx'.symm rfl (hm1'.trans hm1c) hn y'.s pm hps
        (by rw [hpb, hψ]) (fun Z r z j hz => ?_) hT
      rw [← hpm (fun _ => j) (GlobalTheory.FramedBaseChange.chart_le pm hps _)]
      exact GlobalTheory.EndDivisible.gs_appLE r pm z _ _ _ hz _
    obtain ⟨w1, wk, σ, hr1, hrk, hsec, hpt⟩ := hT'
    obtain ⟨θk, hθk, hik⟩ := (GlobalTheory.ArcQBC.through_iff (w := wk) θ σ).2
      (fun z j kk hj hk => hpt _ (𝟙 _) z j kk hj hk)
    obtain ⟨w', hw', hi'⟩ := GlobalTheory.ArcQ.FrBC.exists_isoMaps_cancel n2 m2' k' hsqS.symm (hk'.trans hk) hwn hrk
      hiso (fun _ _ => rfl) hik hθk
    refine ⟨θ', ?_, (GlobalTheory.ArcQ.FrUniq.tie_iff m1' m2' θ' y'.s).2 ⟨w1, w', σ, hr1, hw', hsec,
      fun Z r z j kk hj hk => GlobalTheory.ArcQ.FrBC.gs_of_isoMaps hi' (fun _ _ => rfl) r z j kk hj hk⟩⟩
    intro σ''
    haveI : CompactSpace G.G.left := QuasiCompact.compactSpace_of_compactSpace G.G.hom
    have hgen := existsUnique_mul_pull (f := G.G.hom) (f' := G'.G.hom) (π := n2.φ) G.PP.isLB n2.cart.1 θ
      (fun σ => hθ σ)
    exact existsUnique_mul_of_isoMaps (f' := G'.G.hom) G.PP.isLB hAlb hwn.1 θ' _ hiso hgen σ''
end Main
end GlobalTheory.ThetaBound.Ext
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaBound
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
theorem exists_isExt_and_trans : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T T' : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (iT : T.Fr →+* T'.Fr) (e : ℕ), 0 < e → (∀ a : T.Fr, vV T'.V (iT a) = (e : ℤ) * vV T.V a) → (∃ y' : IntFr Xo c T' (iT.comp io), IsExt y iT e y') ∧ ∀ y' : IntFr Xo c T' (iT.comp io), IsExt y iT e y' → xOf y' = spMap iT ≫ xOf y ∧ ∀ (T'' : CDVR) (iT' : T'.Fr →+* T''.Fr) (e' : ℕ) (y'' : IntFr Xo c T'' (iT'.comp (iT.comp io))), IsExt y' iT' e' y'' → IsExt y (iT'.comp iT) (e' * e) y'' := by
  intro E _ _ _ H Dw l Xo c T T' io y iT e he hv
  letI : Algebra c.F T.Fr := io.toAlgebra
  letI : Algebra c.F T'.Fr := (iT.comp io).toAlgebra
  let ψ : T.Fr →ₐ[c.F] T'.Fr := { iT with commutes' := fun _ => rfl }
  have hψ : ψ.toRingHom = iT := rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := Ext.exists_restrict T T' iT e hv
    obtain ⟨z, hz⟩ := GlobalTheory.FramedBaseChange.exists_frMap GlobalTheory.allSixLaws.1 E H Dw l Xo c T.Fr T'.Fr ψ y.1
    obtain ⟨p, φ0, y0, h0⟩ := y.2.1
    exact ⟨⟨z, ⟨p, ψ.comp φ0, y0, GlobalTheory.FramedBaseChange.trans φ0 ψ h0 hz⟩,
      Ext.integral_of_frMap T T' io iT φ hφ ψ y.1 z hψ hz y.2.2⟩, he, hv, ψ, hψ, hz⟩
  · intro y' hy'
    obtain ⟨_, _, φ1, hφ1, hm1⟩ := hy'
    refine ⟨?_, ?_⟩
    · show y'.1.x = spMap iT ≫ y.1.x
      rw [hm1.1, hφ1]
    · intro T'' iT' e' y'' h2
      letI : Algebra c.F T''.Fr := (iT'.comp (iT.comp io)).toAlgebra
      obtain ⟨he', hv', φ2, hφ2, hm2⟩ := h2
      refine ⟨Nat.mul_pos he' he, fun a => ?_, φ2.comp φ1, ?_, GlobalTheory.FramedBaseChange.trans φ1 φ2 hm1 hm2⟩
      · rw [RingHom.comp_apply, hv', hv a]
        push_cast
        ring
      · ext a
        have h1 := congrArg (fun f : T.Fr →+* T'.Fr => f a) hφ1
        have h2 := congrArg (fun f : T'.Fr →+* T''.Fr => f (iT a)) hφ2
        show φ2 (φ1 a) = iT' (iT a)
        rw [← h2, ← h1]
        rfl
end GlobalTheory.ThetaBound
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GoodThetaBound
section Parts
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PlaceInt GlobalTheory.GoodPts
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem exists_ext [StarRing (𝓞 E)] (hstar : ∀ a : 𝓞 E, star a = H.bar a) {T : CDVR} {io : c.F →+* T.Fr}
    (y : IntFr Xo c T io) (hy : GoodPts.Good y) (M : ℕ) (hM : 0 < M) :
    ∃ (T' : CDVR) (iT : T.Fr →+* T'.Fr) (e : ℕ) (y' : IntFr Xo c T' (iT.comp io))
      (C' : IntegralChartA3 Xo c T' (iT.comp io) y'), IsExt y iT e y' ∧ Good3 C' ∧ AllRat Xo (xOf y') M := by
  obtain ⟨C₁, hC₁⟩ := GlobalTheory.IntChartTrunc.intChart_frTrunc_exists E H Dw l Xo c hstar T io y
  have hgood₁ : Good3 C₁ := ⟨hC₁, unif_of_splitModel C₁.I (splitModel_of_good y hy C₁.I)⟩
  obtain ⟨L, _, _, hL, hrat⟩ := (GlobalTheory.T.torsion_rational_over_finite_extension_level_structure E H Dw l Xo T.Fr (xOf y) M hM).1
  obtain ⟨T₂, i₂, e₂, ψ, φ, he₂, hv₂, hψ, -, -⟩ := GlobalTheory.PlaceExtField.exists_cdvr_finite_extension T L
  obtain ⟨⟨y₂, hext₂⟩, hy⟩ := GlobalTheory.ThetaBound.exists_isExt_and_trans E H Dw l Xo c T T₂ io y i₂ e₂ he₂ hv₂
  have hx₂ := (hy y₂ hext₂).1
  obtain ⟨C₂, hgood₂⟩ :=
    GlobalTheory.ThetaBound.Prep.exists_good_chart_ext E H Dw l Xo c hstar T io y C₁ hgood₁ T₂ i₂ e₂ y₂ hext₂
  have hrat₂ := ((GlobalTheory.T.torsion_rational_over_finite_extension_level_structure E H Dw l Xo L _ M hM).2 hrat).1 T₂.Fr ψ.toRingHom
  have hi : i₂ = ψ.toRingHom.comp (algebraMap T.Fr L) := RingHom.ext fun a => (hψ a).symm
  have hsp : spMap ψ.toRingHom ≫ spMap (algebraMap T.Fr L) ≫ xOf y = xOf y₂ := by
    rw [hx₂, hi, ← Category.assoc]
    congr 1
    simp only [spMap, ← Spec.map_comp]
    rfl
  rw [hsp] at hrat₂
  exact ⟨T₂, i₂, e₂, y₂, C₂, hext₂, hgood₂, hrat₂⟩
end Parts
end GlobalTheory.GoodThetaBound
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaLocalDomain
open GlobalTheory.IndivisibleSection
theorem secBGenerates_of_isUnit {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I} {k : ℕ}
    {α : D.toPre.X} {b g : D.toPre.SecB k α} (hb : SecBGenerates (D := D) k α b) {a₀ : R} (hu : IsUnit a₀)
    (ha₀ : SecIsMul D.toPre.P.A.hom a₀ g b) : SecBGenerates (D := D) k α g := by
  have hL := D.toPre.P.isLB
  have tr : ∀ {a c : R} {s t w : D.toPre.SecB k α}, SecIsMul D.toPre.P.A.hom a s t →
      SecIsMul D.toPre.P.A.hom c t w → SecIsMul D.toPre.P.A.hom (a * c) s w := fun h h' =>
    secIsMul_of_sval hL fun y J hJ => by
      rw [sval_of_secIsMul h _ y hJ, sval_of_secIsMul h' _ y hJ, Category.id_comp, cst_mul', _root_.mul_assoc]
  obtain ⟨u, rfl⟩ := hu
  have hinv : SecIsMul D.toPre.P.A.hom (↑u⁻¹ : R) b g := secIsMul_of_sval hL fun y J hJ => by
    rw [sval_of_secIsMul ha₀ _ y hJ, Category.id_comp, ← _root_.mul_assoc, ← cst_mul', Units.inv_mul, cst_one',
      _root_.one_mul]
  intro s
  obtain ⟨a, ha, hau⟩ := hb s
  refine ⟨a * ↑u⁻¹, tr ha hinv, fun a' ha' => ?_⟩
  rw [← hau _ (tr ha' ha₀), Units.mul_inv_cancel_right]
end GlobalTheory.ThetaLocalDomain
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaLocalDomain
open GlobalTheory.IndivisibleSection
theorem main : Laws → ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R), I ≤ maximalIdeal R → ∀ (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : Unif I D A G) (s : H0 U.LG.L 1), NonzeroOnSpecial U s → IsTheta U s := by
  intro hLaws R _ _ _ _ I hI D A G _ _ U s hs
  obtain ⟨sK, hsK⟩ := exists_pull_val U.LG.isLB s (pullback.fst G.hom (jK R))
    (φ' := fun _ : Fin 1 => pullback.fst G.hom (jK R)) (ε' := fun _ => ((1 : ℕ) : ℤ))
    (fun U _ h => by simp only [Category.comp_id])
  obtain ⟨E, hE, -⟩ := (U.expand 1 le_rfl).1 sK
  obtain ⟨g, hg, hgE⟩ := GlobalTheory.T.expansion_integralSection_integral_noetherianLocal R I hI D A G U.toUnifPre 1 s sK
    (SectionScalarValuation.secScal_of_sval U.LG.isLB fun y J hJ => (hsK _ _ y J hJ).symm) E hE
  obtain ⟨b, hb⟩ := exists_secBGenerates hLaws.secBaseChange R I D
  obtain ⟨a, ha, -⟩ := hb (g 0)
  have hu : IsUnit a := by
    by_contra hn
    obtain ⟨j, hj⟩ := hs
    refine hj (vanish_of_terms_mem hI U.toUnifPre 0 1 s g (hg 0) (fun α => ?_) j)
    rw [zero_add, pow_one]
    by_cases hα : α = 0
    · subst hα
      exact ⟨a, hn, b, ha⟩
    · obtain ⟨c, hc, g', hg'⟩ := GlobalTheory.LevelOneIdeal.main hLaws.globalFns R I D E g hgE α hα
      exact ⟨c, hI hc, g', hg'⟩
  exact fun e => ⟨g, hg e, secBGenerates_of_isUnit hb hu ha⟩
end GlobalTheory.ThetaLocalDomain
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaSectionTest
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
theorem nonzero_and_spans (hG : GlobalFnsSt) (hS : SecBaseChangeSt) [IsNoetherianRing R] (hI : I ≤ maximalIdeal R)
    (U : Unif I D A G) {ϑ : H0 U.LG.L 1} (hϑ : IsTheta U ϑ) :
    (∃ g, G.hom g = closedPoint R ∧ g ∈ nonzeroLocus ϑ) ∧ ∀ σ : H0 U.LG.L 1, ∃ b : R, SecIsMul G.hom b σ ϑ := by
  obtain ⟨sK, hsK⟩ := exists_pull_val U.LG.isLB ϑ (pullback.fst G.hom (jK R))
    (φ' := fun _ : Fin 1 => pullback.fst G.hom (jK R)) (ε' := fun _ => ((1 : ℕ) : ℤ))
    (fun U _ h => by simp only [Category.comp_id])
  obtain ⟨E, hE, -⟩ := (U.expand 1 le_rfl).1 sK
  obtain ⟨g, hg, hgE⟩ := IntegralExpansionLocal.main R I hI D A G U.toUnifPre 1 ϑ sK
    (SectionScalarValuation.secScal_of_sval U.LG.isLB fun y J hJ => (hsK _ _ y J hJ).symm) E hE
  obtain ⟨f, hf, hgen⟩ := hϑ 0
  obtain ⟨th, x, hx, hn⟩ := exists_nonzero_closed hS D.toPre
  obtain ⟨y, rfl⟩ := exists_group_pt hI U.toUnifPre 0 x hx
  obtain ⟨J, hJ⟩ := exists_good' D.toPre.P.isLB y
  obtain ⟨c, hc, -⟩ := hgen th
  have hfu : IsUnit (sval (f 0) (pGl U.toUnifPre 0) y J) := by
    have := isUnit_sval th _ y hn hJ
    rw [sval_of_secIsMul hc _ y hJ] at this
    exact isUnit_of_mul_isUnit_right this
  obtain ⟨a, ha, -⟩ := hgen (g 0)
  let g' : ∀ α, SecBMod D.toPre 1 α := g
  let f' : ∀ α, SecBMod D.toPre 1 α := f
  let θ : SecOver G.hom (LB.LinComb U.LG.L (K := Fin 1) (fun _ => 𝟙 G.left) (fun _ => ((1 : ℕ) : ℤ))) := ϑ
  have hE₀ := expandsAt_add U.toUnifPre (σ := θ) (f := g') (hg 0) (expandsAt_smul U.toUnifPre (-1 : R) (σ := θ) (f := f') hf)
  have h₁ := WeightDvd.dvd_on_group U.toUnifPre 0 1 0 _ θ _ ((secIsMul_iff _ _ _ _).2
    (by rw [neg_one_smul, add_neg_cancel, zero_smul])) hE₀ 0 y J hJ
  have h₂ : (g' + (-1 : R) • f') 0 = (a - 1) • f' 0 := by
    rw [Pi.add_apply, Pi.smul_apply, sub_smul, sub_eq_add_neg, neg_smul, ← (secIsMul_iff _ _ (g' 0) (f' 0)).1 ha]
  rw [h₂, GermDiv.cst_zero, zero_dvd_iff, sval_of_secIsMul ((secIsMul_iff _ _ _ _).2 rfl) _ y hJ,
    hfu.mul_left_eq_zero, cst_sub, cst_one', sub_eq_zero] at h₁
  have hgu : IsUnit (sval (g 0) (pGl U.toUnifPre 0) y J) := by
    rw [sval_of_secIsMul ha _ y hJ, h₁, _root_.one_mul]; exact hfu
  have h0 : ∃ x, D.toPre.P.A.hom x = closedPoint R ∧ x ∈ nonzeroLocus (g 0) :=
    ⟨_, hx, (SectionBaseChange.mem_nonzeroLocus _ _).2 ⟨_, hJ.mem _ _, (isUnit_gs_iff _ y _ (hJ.mem _ _) _).1 hgu⟩⟩
  refine ⟨exists_mem_nonzeroLocus hI U.toUnifPre (hg 0) h0 (LevelOneIdeal.main hG R I D E g hgE), fun σ => ?_⟩
  obtain ⟨b, hb⟩ := exists_eq_smul_group hG hI U (σ := θ) (f := g') hg
    (fun α => (secScal_one_iff D.toPre E α _).1 (hgE α)) (exists_eq_smul hS D.toPre _ h0) σ
  exact ⟨b, (secIsMul_iff _ _ _ _).2 hb⟩
end GlobalTheory.ThetaSectionTest
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaSectionTest
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
theorem exists_isTheta_of_dvr (hLaws : Laws) (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (D : DegData V (maximalIdeal V)) (A : PolAV (Spec (CommRingCat.of (FractionRing V))))
    (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G) :
    ∃ ϑ : H0 U.LG.L 1, IsTheta U ϑ ∧ ∀ s : H0 U.LG.L 1, ∃ b : V, SecIsMul G.hom b s ϑ := by
  have hG := hLaws.globalFns
  obtain ⟨th, hth⟩ := exists_nonzero_closed hLaws.secBaseChange D.toPre
  obtain ⟨Φ, hΦ, -⟩ := FamFree.exists_fam_single (F := FractionRing V) hG D.tau_bimult le_rfl 0
    (resF D.toPre (FractionRing V) 1 0 th)
  have h₀ := (secScal_one_iff D.toPre Φ 0 th).2 hΦ.symm
  have ex : ∀ α, ∃ g : D.toPre.SecB 1 α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing V) α)
      (DegPre.famε 1) (Φ.s α) (D.toPre.famφB α) (DegPre.famε 1) g (DegPre.prB D.toPre (FractionRing V)).left 1 :=
    fun α => by
      by_cases hα : α = 0
      · subst hα
        exact ⟨th, h₀⟩
      · obtain ⟨a, -, g, g', -, h₂⟩ := exists_integral_term hG D Φ th h₀ α hα
        exact ⟨g, h₂⟩
  choose fam hfam using ex
  obtain rfl : fam 0 = th := resF_injective D.toPre (FractionRing V) 1 0
    (((secScal_one_iff D.toPre Φ 0 _).1 (hfam 0)).trans hΦ)
  obtain ⟨σ, hσ⟩ := IntegralExpansion.main hLaws V D A G U 1 le_rfl Φ fam hfam
  obtain ⟨g, hg, hn⟩ := exists_mem_nonzeroLocus le_rfl U.toUnifPre (hσ 0) hth
    (LevelOneIdeal.main hG V _ D Φ fam hfam)
  have h := ThetaLocalDomain.main hLaws V _ le_rfl D A G U σ (nonzeroOnSpecial_of_mem U σ g hg hn)
  exact ⟨σ, h, (nonzero_and_spans hG hLaws.secBaseChange le_rfl U h).2⟩
end GlobalTheory.ThetaSectionTest
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaSectionTest
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
theorem unit_mul_iff_nonzero (hG : GlobalFnsSt) (hS : SecBaseChangeSt) [IsNoetherianRing R] (hI : I ≤ maximalIdeal R)
    (U : Unif I D A G) {ϑ : H0 U.LG.L 1} (hϑ : IsTheta U ϑ) (σ : H0 U.LG.L 1) :
    (∃ u : Rˣ, SecIsMul G.hom (u : R) σ ϑ) ↔ NonzeroOnSpecial U σ := by
  obtain ⟨⟨g, hg, hn⟩, hsp⟩ := nonzero_and_spans hG hS hI U hϑ
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨J, hJ⟩ := exists_good' U.LG.isLB g
    have e := sval_of_secIsMul hu (𝟙 _) g hJ
    have hc : IsUnit (cst (𝟙 _ ≫ G.hom) g u.val) :=
      IsUnit.of_mul_eq_one (cst (𝟙 _ ≫ G.hom) g u⁻¹.val) (by rw [← cst_mul', u.mul_inv, cst_one'])
    exact nonzeroOnSpecial_of_mem U σ g hg ((SectionBaseChange.mem_nonzeroLocus σ _).2 ⟨_, hJ.mem _ (𝟙 _),
      (e ▸ hc.mul (isUnit_sval ϑ (𝟙 _) g hn hJ) : IsUnit (sval σ _ g J))⟩)
  · intro h
    obtain ⟨b, hb⟩ := hsp σ
    obtain ⟨u, rfl⟩ := isUnit_of_nonzeroOnSpecial U hb h
    exact ⟨u, hb⟩
end GlobalTheory.ThetaSectionTest
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaSectionTest
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
theorem spans_iff_nonzero (hG : GlobalFnsSt) (hS : SecBaseChangeSt) [IsNoetherianRing R] (hI : I ≤ maximalIdeal R)
    (U : Unif I D A G) {ϑ : H0 U.LG.L 1} (hϑ : IsTheta U ϑ) (σ : H0 U.LG.L 1) :
    (∀ s : H0 U.LG.L 1, ∃ b : R, SecIsMul G.hom b s σ) ↔ NonzeroOnSpecial U σ := by
  have h₁ : NonzeroOnSpecial U ϑ := (unit_mul_iff_nonzero hG hS hI U hϑ ϑ).1
    ⟨1, (secIsMul_iff _ _ _ _).2 (one_smul R _).symm⟩
  obtain ⟨-, hsp⟩ := nonzero_and_spans hG hS hI U hϑ
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h ϑ
    obtain ⟨c, hc⟩ := hsp σ
    have hu := isUnit_of_nonzeroOnSpecial U (IntegralExpansion.SecIsMul.comp hb hc) h₁
    obtain ⟨u, rfl⟩ := isUnit_of_mul_isUnit_right hu
    exact (unit_mul_iff_nonzero hG hS hI U hϑ σ).1 ⟨u, hc⟩
  · intro h s
    obtain ⟨u, hu⟩ := (unit_mul_iff_nonzero hG hS hI U hϑ σ).2 h
    obtain ⟨b, hb⟩ := hsp s
    refine ⟨b * u⁻¹.val, (secIsMul_iff _ _ _ _).2 ?_⟩
    refine ((secIsMul_iff _ _ _ _).1 hb).trans (Eq.symm ?_)
    refine (congrArg _ ((secIsMul_iff _ _ _ _).1 hu)).trans ((smul_smul _ _ _).trans ?_)
    rw [Units.inv_mul_cancel_right]
end GlobalTheory.ThetaSectionTest
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.GeneratorFrame
theorem thFrame_of_spanning (hL : Laws) {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
    (hϖ : Irreducible ϖ) {D : DegData V (maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G)
    (ϑ : H0 U.LG.L 1) (hsp : ∀ s : H0 U.LG.L 1, ∃ b : V, SecIsMul G.hom b s ϑ)
    (F : Type) [Field F] [Algebra (FractionRing V) F] (σ : U.toUnifPre.SecGF F 1)
    (hσ : GeneratorPullback.SecScal U.LG.L (fun _ : Fin 1 => UnifPre.gFK (R := V) (G := G) F) (fun _ => ((1 : ℕ) : ℤ)) σ
      (fun _ : Fin 1 => 𝟙 G.left) (fun _ => ((1 : ℕ) : ℤ)) ϑ (UnifPre.gFK (R := V) (G := G) F) 1)
    (θ : Fam D.toPre F 1) (hθ : U.toUnifPre.ExpandsG F 1 σ θ) : ThFrame D ϖ F θ := by
  obtain ⟨ϑ₀, h₀, -⟩ := ThetaSectionTest.exists_isTheta_of_dvr hL V D A G U
  have hϑ : IsTheta U ϑ := ThetaLocalDomain.main hL V _ le_rfl D A G U ϑ
    ((ThetaSectionTest.spans_iff_nonzero hL.globalFns hL.secBaseChange le_rfl U h₀ ϑ).1 hsp)
  obtain ⟨sK, hsK⟩ := IndivisibleSection.exists_pull_val U.LG.isLB ϑ (pullback.fst G.hom (jK V))
    (φ' := fun _ : Fin 1 => pullback.fst G.hom (jK V)) (ε' := fun _ => ((1 : ℕ) : ℤ))
    (fun U _ h => by simp only [Category.comp_id])
  obtain ⟨E, hE, -⟩ := (U.expand 1 le_rfl).1 sK
  obtain ⟨g, hgE, hg⟩ := GlobalTheory.T.expansion_of_integral_section_is_integral V ϖ hϖ D A G U.toUnifPre 1 ϑ sK
    (SectionScalarValuation.secScal_of_sval U.LG.isLB fun y J hJ => (hsK _ _ y J hJ).symm) E hE
  obtain ⟨θ', hθ'⟩ := FamBaseChange.main hL.globalFns V (maximalIdeal V) D 1 E g hg F
  have hx : U.toUnifPre.ExpandsG F 1 σ θ' := ⟨1, fun _ => 1, fun _ => ϑ, fun _ => g, fun _ e => hgE e,
    secLin_of_secScal _ hσ, fun α => secLin_of_secScal _ (hθ' α)⟩
  obtain rfl : θ = θ' :=
    ((FieldBaseChange.expandsG_bijective U.toUnifPre F hL.globalFns le_rfl (U.expand 1 le_rfl)).1 σ).unique hθ hx
  refine ⟨g 0, θ.s 0, hθ' 0, fun _ => rfl, ?_⟩
  rintro ⟨g', hg''⟩
  have hg' : SecIsMul D.toPre.P.A.hom ϖ (g 0) g' := hg''
  obtain ⟨f, hfE, hf⟩ := hϑ 0
  have hd := GlobalTheory.expandsAt_sub V _ D A G U.toUnifPre 0 1 ϑ ϑ SecOps.secZero f g
    (fun α => SecOps.secAdd (f α) (SecOps.secNeg (g α))) (fun j => (sub_self _).symm)
    (fun α j => (sub_eq_add_neg _ _).symm) hfE (hgE 0)
  obtain ⟨h, hh⟩ := (GlobalTheory.ExtDiv.main V ϖ hϖ D A G U.toUnifPre 0 1 0 _).1
    (WeightPf.weightIndep V _ D A G U.toUnifPre 0 1 _ _ (fun j => map_zero _) hd 0)
  rw [zero_add, pow_one] at hh
  refine hϖ.not_isUnit (ThetaNu.isUnit_of_generates (t := SecOps.secAdd h g') hf fun j => ?_)
  have e₁ : (f 0).f j + - (g 0).f j = _ := hh j
  have e₂ := hg' j
  show _ = _ * (h.f j + g'.f j)
  rw [mul_add, ← e₁, ← e₂, neg_add_cancel_right]
end GlobalTheory.GeneratorFrame
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.GeneratorFrame
theorem main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (ϖ : T.V), Irreducible ϖ → ∀ (F : Type) [Field F] [Algebra T.Fr F], letI := io.toAlgebra; letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra; ∀ (φ : T.Fr →ₐ[c.F] F), φ.toRingHom = algebraMap T.Fr F → ∀ (yF : FrPt Xo c F), FrMap φ y yF → ∀ (σ : P.U.toUnifPre.SecGF F 1) (θ : Fam P.D.toPre F 1), SecTieF I P F yF.x 1 σ yF.s → P.U.toUnifPre.ExpandsG F 1 σ θ → ThFrame P.D ϖ F θ := by
  intro E _ _ _ H Dw l Xo c T io y I P ϖ hϖ F _ _ φ hφ yF hy σ θ ht hθ
  let _ := io.toAlgebra
  let _ : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra
  obtain ⟨hx, -, pm, hp₁, hp₂, hpm⟩ := hy
  rw [hφ] at hx hp₂
  obtain ⟨ϑ, hsp, hϑ⟩ := exists_spanning I.G.G.hom (congrArg RigLB.L P.bundle).symm I.θ
    (fun s => (I.θgen s).exists) I.m2.φ I.w2 I.σ I.θ2 I.maps2 I.pull
  refine thFrame_of_spanning GlobalTheory.firstFiveLaws.1 hϖ P.U ϑ hsp F σ
    (SectionScalarValuation.secScal_of_sval P.U.LG.isLB fun z J₂ hJ₂ => ?_) θ hθ
  let a : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ Sp F :=
    (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left
  have w : UnifPre.gFK (R := T.V) (G := I.G.G) F ≫ I.G.G.hom =
      (a ≫ spMap (algebraMap T.Fr F)) ≫ spMap (algebraMap T.V T.Fr) := by
    have e₁ : (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ pullback.snd I.G.G.hom (jK T.V) =
        a ≫ spMap (algebraMap T.Fr F) :=
      (Over.w (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).trans
        (Over.w (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).symm
    rw [← e₁]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
  obtain ⟨r, hr₁, hr₂⟩ : ∃ r : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ I.t'.G.left,
      r ≫ I.m2.φ = UnifPre.gFK (R := T.V) (G := I.G.G) F ∧ r ≫ I.t'.G.hom = a ≫ spMap (algebraMap T.Fr F) :=
    ⟨I.m2.cart.1.lift _ _ w, I.m2.cart.1.lift_fst _ _ w, I.m2.cart.1.lift_snd _ _ w⟩
  have w₁ : I.m1.φ ≫ Xo.univ.t.G.hom = I.t'.G.hom ≫ y.x := I.m1.cart.1.w
  obtain ⟨g, hg₁, hg₂⟩ : ∃ g : I.t'.G.left ⟶ Gx y.x, g ≫ (snd (Over.mk y.x) Xo.univ.t.G).left = I.m1.φ ∧
      g ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = I.t'.G.hom :=
    ⟨pullback.lift (f := y.x) (g := Xo.univ.t.G.hom) _ _ w₁.symm, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  have w₂ : a ≫ yF.x = (r ≫ I.m1.φ) ≫ Xo.univ.t.G.hom := by
    rw [Category.assoc, w₁, ← Category.assoc, hr₂, hx, Category.assoc]
  obtain ⟨zU, hz₁, hz₂⟩ : ∃ zU : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ Gx yF.x,
      zU ≫ (snd (Over.mk yF.x) Xo.univ.t.G).left = r ≫ I.m1.φ ∧ zU ≫ (fst (Over.mk yF.x) Xo.univ.t.G).left = a :=
    ⟨pullback.lift (f := yF.x) (g := Xo.univ.t.G.hom) _ _ w₂, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  have hz₃ : zU ≫ (fst (Over.mk yF.x) Xo.univ.t.G).left ≫ spMap (algebraMap T.Fr F) = r ≫ I.t'.G.hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz₂).trans hr₂.symm)
  have hc : zU ≫ pm = r ≫ g := by
    refine pullback.hom_ext (f := y.x) (g := Xo.univ.t.G.hom) ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (zU ≫ ·) hp₂).trans (hz₃.trans
        ((congrArg (r ≫ ·) hg₂).symm.trans (Category.assoc _ _ _).symm)))
    · exact (Category.assoc _ _ _).trans ((congrArg (zU ≫ ·) hp₁).trans (hz₁.trans
        ((congrArg (r ≫ ·) hg₁).symm.trans (Category.assoc _ _ _).symm)))
  choose J₁ hJ₁ using fun χ : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ Xo.univ.t.G.left =>
    exists_chart Xo.univ.t.PP.isLB (χ z)
  obtain ⟨j', hj'⟩ := exists_chart I.t'.PP.isLB (r z)
  have key := ht.2 _ r (𝟙 _) zU ((Category.id_comp _).trans hr₁.symm) hz₁ ((Category.id_comp _).trans hz₂.symm) hz₃
    z J₁ J₂ j' hJ₁ hJ₂ hj'
  have h₁ : r z ∈ (Xo.univ.t.PP.L.pull I.m1.φ).U (fun _ => J₁ (r ≫ I.m1.φ)) := mem_pull.2 (hJ₁ (r ≫ I.m1.φ))
  have le₁ : (Xo.univ.t.PP.L.pull I.m1.φ).U (fun _ => J₁ (r ≫ I.m1.φ)) ≤
      g ⁻¹ᵁ (PPx y.x).U (fun _ => J₁ (r ≫ I.m1.φ)) := fun x hx => Set.mem_iInter.2 fun _ => by
    have := mem_pull.1 hx
    rw [← hg₁] at this ⊢
    exact this
  have le₂ : (PPx yF.x).U (fun _ => J₁ (r ≫ I.m1.φ)) ≤ pm ⁻¹ᵁ (PPx y.x).U (fun _ => J₁ (r ≫ I.m1.φ)) :=
    fun x hx => Set.mem_iInter.2 fun _ => by
      have : (snd (Over.mk yF.x) Xo.univ.t.G).left x ∈ Xo.univ.t.PP.L.U (J₁ (r ≫ I.m1.φ)) := Set.mem_iInter.1 hx 0
      rw [← hp₁] at this
      exact this
  have h₂ : zU z ∈ (PPx yF.x).U (fun _ => J₁ (r ≫ I.m1.φ)) := Set.mem_iInter.2 fun _ => by
    have := hJ₁ (r ≫ I.m1.φ)
    generalize J₁ (r ≫ I.m1.φ) = i at this ⊢
    rw [← hz₁] at this
    exact this
  have v₁ : sval yF.s zU z J₁ = (gv I.w1 r z (fun _ => J₁ (r ≫ I.m1.φ)) j').val * gs r z _ (I.σ.f j') := by
    refine Eq.trans ?_ (gs_isoMaps I.maps1 r z _ j' h₁ hj')
    refine (sval_of yF.s zU z J₁ (fun _ => J₁ (r ≫ I.m1.φ)) (fun _ => congrArg J₁ hz₁)).trans ?_
    refine (congrArg (gs zU z _) (hpm _ le₂).symm).trans ((gs_appLE' zU pm z _ _ le₂ h₂ _).trans ?_)
    rw [hc]
    exact ((congrArg (gs r z _) (I.gen1 g hg₁ hg₂ _ le₁)).trans (gs_appLE' r g z _ _ le₁ h₁ _)).symm
  refine ((congrArg (fun q => sval ϑ q z J₂) ((Category.id_comp _).trans hr₁.symm)).trans
    (hϑ _ r z J₂ j' hJ₂ hj')).trans ?_
  rw [pow_one, pow_one] at key
  refine (Units.mul_left_inj (gv I.w1 r z (fun _ => J₁ (r ≫ I.m1.φ)) j')).1 (Eq.trans ?_ key.symm)
  refine Eq.trans ?_ (congrArg (· * _) v₁.symm)
  ring
end GlobalTheory.GeneratorFrame
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.thetaFrame_expansion_framedPoint_generator : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (ϖ : T.V), Irreducible ϖ → ∀ (F : Type) [Field F] [Algebra T.Fr F], letI := io.toAlgebra; letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra; ∀ (φ : T.Fr →ₐ[c.F] F), φ.toRingHom = algebraMap T.Fr F → ∀ (yF : FrPt Xo c F), FrMap φ y yF → ∀ (σ : P.U.toUnifPre.SecGF F 1) (θ : Fam P.D.toPre F 1), SecTieF I P F yF.x 1 σ yF.s → P.U.toUnifPre.ExpandsG F 1 σ θ → ThFrame P.D ϖ F θ := by
  first | exact @GlobalTheory.GeneratorFrame.main | exact GlobalTheory.GeneratorFrame.main | (intros; apply GlobalTheory.GeneratorFrame.main <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
namespace GlobalTheory.GeneratorNu
theorem main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (xF : Sp F ⟶ Xo.X) (h : ptO Xo xF ⟶ ptO Xo (xOf y)), h.left = spMap (algebraMap T.Fr F) → ∀ hh : SecN Xo xF 1, IsPullSec Xo.univ.t.G Xo.univ.t.PP.L ((1 : ℕ) : ℤ) (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) (sOf1 y) hh → (∀ σ s, SecTieF I P F xF 1 σ hh → P.U.toUnifPre.ExpandsG F 1 σ s → NuGe P.D Q F v 1 s 0) := by
  intro E _ _ _ H Dw l Xo c T io y I P _ ϖ hϖ Q hQ F _ _ _ _ _ v hv xF h hl hh hpull σ s htie hexp
  letI := io.toAlgebra
  letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra
  let φ : T.Fr →ₐ[c.F] F := { algebraMap T.Fr F with commutes' := fun _ => rfl }
  obtain ⟨z, hz⟩ := GlobalTheory.Frames.FramedBaseChange.exists_frMap GlobalTheory.lawsFieldsSeparately.2.1 E H Dw l Xo c _ _ φ y.1
  have hx : xF = z.x := by
    have := Over.w h
    rw [hl] at this
    exact this.symm.trans hz.1.symm
  subst hx
  have hs : ∀ j, hh.f j = z.s.f j := by
    obtain ⟨-, -, pm, h1, h2, h3⟩ := hz
    have e : pm = (h ▷ Xo.univ.t.G).left := by
      apply pullback.hom_ext
      · refine h2.trans ?_
        have := congrArg Over.Hom.left (whiskerRight_fst h Xo.univ.t.G)
        rw [Over.comp_left, Over.comp_left, hl] at this
        exact this.symm
      · refine h1.trans ?_
        have := congrArg Over.Hom.left (whiskerRight_snd h Xo.univ.t.G)
        rw [Over.comp_left] at this
        exact this.symm
    subst e
    intro j
    exact (hpull j).trans (h3 j _)
  have hs' : hh = z.s := by
    cases hh
    rcases hzs : z.s with ⟨f, hf⟩
    rw [hzs] at hs
    congr
    exact funext hs
  subst hs'
  exact nuGe_of_thFrame hϖ P.D Q hQ F v hv s (GlobalTheory.T.thetaFrame_expansion_framedPoint_generator E H Dw l Xo c T io y.1 I P ϖ hϖ F φ rfl z hz σ s htie hexp)
end GlobalTheory.GeneratorNu
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.generator_section_expansion_nu_nonneg : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (xF : Sp F ⟶ Xo.X) (h : ptO Xo xF ⟶ ptO Xo (xOf y)), h.left = spMap (algebraMap T.Fr F) → ∀ hh : SecN Xo xF 1, IsPullSec Xo.univ.t.G Xo.univ.t.PP.L ((1 : ℕ) : ℤ) (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) (sOf1 y) hh → (∀ σ s, SecTieF I P F xF 1 σ hh → P.U.toUnifPre.ExpandsG F 1 σ s → NuGe P.D Q F v 1 s 0) := by
  first | exact @GlobalTheory.GeneratorNu.main | exact GlobalTheory.GeneratorNu.main | (intros; apply GlobalTheory.GeneratorNu.main <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.SymActExpansion
theorem exists_root_of_unity (hL : Laws) {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {D : DegData V (maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G)
    {F : Type} [Field F] [Algebra (FractionRing V) F] {k : ℕ} (hk : 1 ≤ k)
    {W : LB.Iso (A.L.pull U.gen.hom.left) (U.LG.L.pull (pullback.fst G.hom (jK V)))} (hW : W.IsGen)
    (θ : ThetaGrp A.A A.L (k : ℤ) (TFK (R := V) F)) {p : QkPt D.toPre F k} (hp : QkToAkU U.toUnifPre F k p θ.pt)
    (hc : LB.Gen.Corr A.L _ _ _ _ (Out.powGen A.A A.L (k : ℤ) θ k) (LB.oneGen A.L))
    {t t' : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := V) F))} {s s₀ s₁ : Fam D.toPre F k}
    (hs : U.ExpandsF F k W t s) (hact : IsActOf A.A A.L (k : ℤ) θ t t')
    {w : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k))} (hw : w.IsGen) {ζ : F}
    (hf : FinOrd D F k p w ζ) (r₀ : PhiRel D.toPre F k p w s s₀) (r₁ : Fam.IsSmul D.toPre F ζ s₀ s₁) :
    ∃ (u : F) (s' : Fam D.toPre F k), (∃ m : ℕ, 0 < m ∧ u ^ m = 1) ∧ Fam.IsSmul D.toPre F u s₁ s' ∧
      U.ExpandsF F k W t' s' := by
  obtain ⟨hx, hp⟩ := hp W hW
  obtain ⟨w₀, hw₀, hΦθ⟩ := hp θ rfl
  obtain ⟨hB₁, hB₂⟩ := expansion_bijective_over_fields hL.globalFns V (maximalIdeal V) D A G U F k hk W hW
  obtain ⟨Φ₀, hΦ⟩ := phiFun_of hL V (maximalIdeal V) D F k hk p w₀ hw₀
  obtain ⟨Φ, hΦw⟩ := phiFun_of hL V (maximalIdeal V) D F k hk p w hw
  choose act hact' using fun x : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := V) F)) =>
    (VVRank.exists_isTwistPull A.A A.isLB θ.isGen x : ∃ y, IsActOf A.A A.L (k : ℤ) θ x y)
  have key : ∀ i : ℕ, U.ExpandsF F k W (act^[i] t) (((Φ₀ : Module.End F (Fam D.toPre F k)) ^ i) s) := by
    intro i
    induction i with
    | zero => exact hs
    | succ i ih =>
      obtain ⟨s₁, hs₁, -⟩ := hB₁ (act^[i + 1] t)
      have h₁ := (hΦ _ _).1 (hΦθ _ _ _ _ ih hs₁ (by rw [Function.iterate_succ_apply']; exact hact' _))
      rw [pow_succ', Module.End.mul_apply, ← h₁]; exact hs₁
  have hcyc := thetaGrp_act_iterate_eq_of_pow_eq_one _ A.A A.L A.isLB (k : ℤ) _ θ k hx hc
    (fun i => act^[i.val] t) (fun i => by
      show IsActOf _ _ _ _ (act^[i.val] t) (act^[i.val + 1] t)
      rw [Function.iterate_succ_apply']; exact hact' _)
  have he : act^[k] t = t := by
    have ext : ∀ a b : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := V) F)), (∀ j, a.f j = b.f j) → a = b := by
      rintro ⟨a, _⟩ ⟨b, _⟩ h
      obtain rfl : a = b := funext h
      rfl
    exact ext _ _ hcyc
  have h₅ := key k
  rw [he] at h₅
  have h₆ : ((Φ₀ : Module.End F (Fam D.toPre F k)) ^ k) s = s := (hB₁ t).unique h₅ hs
  obtain ⟨s', hs', -⟩ := hB₁ t'
  obtain rfl : s' = Φ₀ s := (hΦ _ _).1 (hΦθ _ _ _ _ hs hs' hact)
  obtain rfl : s₀ = Φ s := (hΦw _ _).1 r₀
  obtain rfl : s₁ = ζ • Φ s := (DVR.isSmul_iff _ _ _).1 r₁
  obtain ⟨M, hM, hζ⟩ := (ThetaFinOrd.finOrd_iff p w ζ Φ hΦw).1 hf
  obtain ⟨c, rfl⟩ := ThetaFinOrd.exists_scalar hL.globalFns p w₀ w hw₀ hw Φ₀ Φ (fun _ => (hΦ _ _).2 rfl)
    (fun _ => (hΦw _ _).2 rfl)
  by_cases h0 : s = 0
  · refine ⟨1, _, ⟨1, one_pos, one_pow _⟩, (DVR.isSmul_iff _ _ _).2 ?_, hs'⟩
    simp [h0]
  have a₁ : ∀ n : ℕ, (((c • Φ : Module.End F (Fam D.toPre F k)) ^ k) ^ n) s = s := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Module.End.mul_apply, h₆, ih]
  have a₂ : ((ζ • Φ : Module.End F (Fam D.toPre F k)) ^ (k * M)) s = s := by
    rw [mul_comm k M, pow_mul, hζ, one_pow]; rfl
  have a₃ := a₁ M
  rw [← pow_mul] at a₃
  rw [smul_pow, LinearMap.smul_apply] at a₂ a₃
  have hkM : 0 < k * M := Nat.mul_pos hk hM
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hkM.ne', zero_smul] at a₂
    exact h0 a₂.symm
  have hv : ((Φ : Module.End F (Fam D.toPre F k)) ^ (k * M)) s ≠ 0 := fun e => by
    rw [e, smul_zero] at a₂
    exact h0 a₂.symm
  have a₄ : c ^ (k * M) = ζ ^ (k * M) := smul_left_injective F hv (a₃.trans a₂.symm)
  refine ⟨c / ζ, _, ⟨k * M, hkM, by rw [div_pow, a₄, div_self (pow_ne_zero _ hζ0)]⟩,
    (DVR.isSmul_iff _ _ _).2 ?_, hs'⟩
  rw [smul_smul, div_mul_cancel₀ _ hζ0, LinearMap.smul_apply]
end GlobalTheory.SymActExpansion
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.SymActExpansion
open scoped CategoryTheory.Obj
theorem exists_expandsG_of_isSymAct : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] (xF : Sp F ⟶ Xo.X), xF = spMap (algebraMap T.Fr F) ≫ (letI := io.toAlgebra; y.x) → ∀ (q : ℕ), 1 ≤ q → ∀ (σ σ' : P.U.toUnifPre.SecGF F q) (hh hh' : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF))) (s t₀ t : Fam P.D.toPre F q) (x : TFK (R := T.V) F ⟶ P.A.A) (b : ptO Xo xF ⟶ Xo.univ.t.G) (p : QkPt P.D.toPre F q) (w : LB.Gen (LB.LinComb P.D.toPre.P.L (DegPre.lineφ P.D.toPre F p.g.b) (DegPre.lineε q))) (ζ : F), SecTieF I P F xF q σ hh → SecTieF I P F xF q σ' hh' → P.U.toUnifPre.ExpandsG F q σ s → IsSymAct Xo.univ.t.G Xo.univ.t.PP q b hh hh' → PtTieF I P F xF x b → P.ToA F q p x → w.IsGen → FinOrd P.D F q p w ζ → PhiRel P.D.toPre F q p w s t₀ → Fam.IsSmul P.D.toPre F ζ t₀ t → ∃ (u : F) (t' : Fam P.D.toPre F q), (∃ m : ℕ, 0 < m ∧ u ^ m = 1) ∧ Fam.IsSmul P.D.toPre F u t t' ∧ P.U.toUnifPre.ExpandsG F q σ' t' := by
  intro E _ _ _ H Dw l Xo c T io y I P F _ _ _ xF hxF q hq σ σ' hh hh' s t₀ t x b p w ζ tσ tσ' hσ
    ⟨_, U, hU, hUa⟩ ⟨r, hr, hr1, hr2⟩ hp hw hf r₀ r₁
  letI := H.starRing
  letI := io.toAlgebra
  have hL : Laws := abelianSchemeLaws_all.1
  have := P.U.gen_hom
  have := P.A.isAb.comm
  have gpG : IsGrpPullback P.A.A I.G.G (jK T.V) (P.U.gen.inv.left ≫ pullback.fst I.G.G.hom (jK T.V)) := by
    have : IsMonHom P.U.gen.symm.hom := by show IsMonHom P.U.gen.inv; infer_instance
    exact ((isGrpPullback_of_iso P.U.gen.symm).comp (isGrpPullback_pullback I.G.G (jK T.V))).congr
      (Category.id_comp _) rfl
  obtain ⟨e, he, eφ⟩ := grpPullback_iso gpG I.m2.cart
  have gp : IsGrpPullback P.A.A Xo.univ.t.G y.x (e.hom.left ≫ I.m1.φ) :=
    ((isGrpPullback_of_iso e).comp I.m1.cart).congr (Category.id_comp _) rfl
  have i₁ : P.U.gen.inv.left ≫ P.U.gen.hom.left = 𝟙 _ := by rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  have i₂ : P.U.gen.hom.left ≫ P.U.gen.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id, Over.id_left]
  have h₀ := Xo.univ.t.PP.isLB
  obtain ⟨W, ω, hW, hω, rel⟩ := exists_isos h₀ I.t'.PP.isLB P.U.LG.isLB P.A.isLB I.rig1.1
    (isoCast_isGen (congrArg RigLB.L P.bundle).symm _ I.rig2.1) i₁ i₂ eφ P.U.ext
  have hr' : r = x.left ≫ e.hom.left := by
    refine I.m2.cart.1.hom_ext ?_ ?_
    · rw [Category.assoc, eφ]
      exact hr2.trans (by rw [Over.comp_left, Category.assoc])
    · rw [Category.assoc, Over.w, Over.w]
      exact hr
  have hx : (𝟙 (Sp F) : (TFK (R := T.V) F).left ⟶ (ptO Xo xF).left) ≫ b.left = x.left ≫ e.hom.left ≫ I.m1.φ := by
    rw [← Category.assoc, ← hr', hr1]
    exact Category.id_comp _
  have hb := TranslMove.base_comm gp (T := TFK (R := T.V) F) (T₀ := ptO Xo xF) (τ := 𝟙 (Sp F)) (x := x) (x₀ := b) hx
  obtain ⟨Ψ, h₁, h₂⟩ : ∃ Ψ : (TFK (R := T.V) F ⊗ P.A.A).left ⟶ (ptO Xo xF ⊗ Xo.univ.t.G).left,
      Ψ ≫ (fst _ Xo.univ.t.G).left = (fst _ P.A.A).left ≫ 𝟙 (Sp F) ∧
        Ψ ≫ (snd _ Xo.univ.t.G).left = (snd _ P.A.A).left ≫ e.hom.left ≫ I.m1.φ :=
    ⟨pullback.lift ((fst _ P.A.A).left ≫ 𝟙 (Sp F)) ((snd _ P.A.A).left ≫ e.hom.left ≫ I.m1.φ) (by
      rw [Category.assoc, Category.assoc, hb, gp.1.w, ← Category.assoc, ← Category.assoc, Over.w, Over.w]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨θ, hθ, a⟩ := TranslMove.exists_symLift gp (T := TFK (R := T.V) F) (T₀ := ptO Xo xF) (τ := 𝟙 (Sp F)) h₀ P.A.isLB hω h₁ h₂
    (fun θ => TranslMove.pt_pow_eq_one hL.kerPow P.A q rfl θ) hx hU
  obtain ⟨t₁, R₁⟩ : ∃ t₁ : LB.Sec (LPow P.A.A P.A.L (q : ℤ) (TFK (R := T.V) F)), TranslMove.SecRel ω Ψ hh t₁ := by
    obtain ⟨s, hs⟩ := ConstFam.exists_secThrough (φ' := fun _ : Fin 1 => (snd (TFK (R := T.V) F) P.A.A).left)
      (φ := fun _ => (snd (ptO Xo xF) Xo.univ.t.G).left) (ε := fun _ => (q : ℤ)) hω h₀ P.A.isLB (fun _ => h₂.symm) hh
    refine ⟨s, fun Z r z J J' hJ hJ' => (hs.sval (fun _ => h₂.symm) r hJ hJ').trans ?_⟩
    rw [Fin.prod_univ_one]
    rfl
  obtain ⟨t₂, act, R₂⟩ := a _ _ _ hUa R₁
  have g₁ : (P.U.genF F).left ≫ (snd (TFK (R := T.V) F) P.A.A).left =
      (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ P.U.gen.hom.left := by
    rw [← Over.comp_left, lift_snd, Over.comp_left]
  have g₂ : (P.U.genF F).left ≫ (fst (TFK (R := T.V) F) P.A.A).left =
      (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left := by
    rw [← Over.comp_left, lift_fst]
  have key : ∀ (σ : P.U.toUnifPre.SecGF F q) (hh : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF)))
      (t : LB.Sec (LPow P.A.A P.A.L (q : ℤ) (TFK (R := T.V) F))), SecTieF I P F xF q σ hh →
      TranslMove.SecRel ω Ψ hh t → GeneratorPullback.IsoRelM P.A.L P.U.LG.L P.U.gen.hom.left (pullback.fst I.G.G.hom (jK T.V)) W
        (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left q
        (snd (TFK (R := T.V) F) P.A.A).left (P.U.genF F).left t
        (UnifPre.gFK (R := T.V) (G := I.G.G) F) (𝟙 _) σ := by
    intro σ hh t tσ R
    refine BoxExpansion.isoRel_of_val P.A.isLB P.U.LG.isLB g₁ (Category.id_comp _) fun z JA JG hJA hJG => ?_
    obtain ⟨J₀, hJ₀⟩ := TranslMove.exists_good_pt h₀ z
    obtain ⟨J', hJ'⟩ := TranslMove.exists_good_pt I.t'.PP.isLB z
    obtain ⟨m, hm⟩ : ∃ m, m = (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left := ⟨_, rfl⟩
    have c₂ : ((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m2.φ = m ≫ pullback.fst I.G.G.hom (jK T.V) := by
      rw [Category.assoc, eφ, Category.assoc, ← Category.assoc P.U.gen.hom.left, i₂, Category.id_comp]
    have a₁ := tσ.2 _ ((m ≫ P.U.gen.hom.left) ≫ e.hom.left) (𝟙 _) ((P.U.genF F).left ≫ Ψ)
      (by rw [c₂, hm, Category.id_comp])
      (by rw [Category.assoc, h₂, ← Category.assoc, g₁, hm]; simp only [Category.assoc])
      (by rw [Category.assoc, h₁, ← Category.assoc, g₂, Category.id_comp]; exact (Category.comp_id _).symm)
      (by
        rw [← Category.assoc, Category.assoc _ Ψ, h₁, ← Category.assoc, g₂, Category.assoc _ e.hom.left, Over.w,
          Category.assoc m, Over.w, hm, Over.w]
        exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Over.w (fst (TFK (R := T.V) F) _)))
      z J₀ JG (J' ((m ≫ P.U.gen.hom.left) ≫ e.hom.left)) hJ₀ hJG (hJ' _)
    have a₂ := R _ (P.U.genF F).left z J₀ JA hJ₀ hJA
    have a₃ := rel _ m z (J₀ (((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m1.φ))
      (J' ((m ≫ P.U.gen.hom.left) ≫ e.hom.left)) (JG (((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m2.φ))
      (JA (m ≫ P.U.gen.hom.left)) (hJ₀ (((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m1.φ))
      (hJ' ((m ≫ P.U.gen.hom.left) ≫ e.hom.left)) (hJG (((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m2.φ))
      (hJA (m ≫ P.U.gen.hom.left))
    rw [g₁, ← hm, TranslMove.wv, ← Category.assoc _ e.hom.left, zpow_natCast] at a₂
    rw [← hm, ← c₂]
    have alg : ∀ {S : Type} [CommRing S] (n : ℕ) (o w₂ W w₁ : Sˣ) (s h t : S), o * w₂ = W * w₁ →
        h = (o ^ n).val * t → s * w₁.val ^ n = h * w₂.val ^ n → s = (W ^ n).val * t := by
      intro S _ n o w₂ W w₁ s h t e₁ e₂ e₃
      refine (Units.mul_left_inj (w₁ ^ n)).1 ?_
      rw [mul_right_comm, ← Units.val_mul, ← mul_pow, ← e₁, mul_pow, Units.val_mul, mul_right_comm, ← e₂,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, e₃]
    exact alg q _ _ _ _ _ _ _ a₃ a₂ a₁
  obtain ⟨u, s', hu, hs, σ'', k₁, k₂⟩ := exists_root_of_unity hL P.U hq hW θ (hθ.pt_eq ▸ hp) hθ.pow_eq
    ⟨σ, key σ hh t₁ tσ R₁, hσ⟩ act hw hf r₀ r₁
  obtain rfl : σ' = σ'' := FieldBaseChange.sec_ext' P.U.LG.isLB fun z JG hJG => by
    obtain ⟨JA, hJA⟩ := TranslMove.exists_good_pt P.A.isLB z
    have a₁ := BoxExpansion.isoRel_val (key σ' hh' t₂ tσ' R₂) (𝟙 _) z hJA hJG
    have a₂ := BoxExpansion.isoRel_val k₁ (𝟙 _) z hJA hJG
    have := a₁.trans a₂.symm
    rwa [Category.id_comp] at this
  exact ⟨u, s', hu, hs, k₂⟩
end GlobalTheory.SymActExpansion
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.symmetric_lift_acts_root_of_unity_on_expansions : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] (xF : Sp F ⟶ Xo.X), xF = spMap (algebraMap T.Fr F) ≫ (letI := io.toAlgebra; y.x) → ∀ (q : ℕ), 1 ≤ q → ∀ (σ σ' : P.U.toUnifPre.SecGF F q) (hh hh' : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF))) (s t₀ t : Fam P.D.toPre F q) (x : TFK (R := T.V) F ⟶ P.A.A) (b : ptO Xo xF ⟶ Xo.univ.t.G) (p : QkPt P.D.toPre F q) (w : LB.Gen (LB.LinComb P.D.toPre.P.L (DegPre.lineφ P.D.toPre F p.g.b) (DegPre.lineε q))) (ζ : F), SecTieF I P F xF q σ hh → SecTieF I P F xF q σ' hh' → P.U.toUnifPre.ExpandsG F q σ s → IsSymAct Xo.univ.t.G Xo.univ.t.PP q b hh hh' → PtTieF I P F xF x b → P.ToA F q p x → w.IsGen → FinOrd P.D F q p w ζ → PhiRel P.D.toPre F q p w s t₀ → Fam.IsSmul P.D.toPre F ζ t₀ t → ∃ (u : F) (t' : Fam P.D.toPre F q), (∃ m : ℕ, 0 < m ∧ u ^ m = 1) ∧ Fam.IsSmul P.D.toPre F u t t' ∧ P.U.toUnifPre.ExpandsG F q σ' t' := by
  first | exact @GlobalTheory.SymActExpansion.exists_expandsG_of_isSymAct | exact GlobalTheory.SymActExpansion.exists_expandsG_of_isSymAct | (intros; apply GlobalTheory.SymActExpansion.exists_expandsG_of_isSymAct <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
namespace GlobalTheory.PlaceInt
theorem nuGe_zero_of_moves : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (xF : Sp F ⟶ Xo.X) (h : ptO Xo xF ⟶ ptO Xo (xOf y)), h.left = spMap (algebraMap T.Fr F) → ∀ (k : ℕ) (b : ptO Xo xF ⟶ Xo.univ.t.G) (hh hh' : SecN Xo xF k), 1 ≤ k → Moves Xo b hh hh' → (∀ σ s, SecTieF I P F xF k σ hh → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0) → (∀ σ s, SecTieF I P F xF k σ hh' → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0) := by
  intro E _ _ _ H Dw l Xo c T io y I P hT ϖ hϖ Q hQ F _ _ _ _ _ v hv xF h hl k b hh hh' hk hmv hν σ' s' hσ' hs'
  have hL : Laws := GlobalTheory.firstFiveLaws.1
  have h3 : FiniteOrderValuationInvariance := (GlobalTheory.twisting_statements_of_laws hL GlobalTheory.twistBaseChange).2.1
  have hx := hσ'.base
  obtain ⟨⟨σ, hσ, -⟩, hex⟩ := GlobalTheory.T.existsUnique_compatibleSection_expansion_integralFramedPoint E H Dw l Xo c T io y I P hT ϖ hϖ Q hQ F v hv xF h hl k hk hh
  obtain ⟨s, hs, -⟩ := hex σ hσ
  obtain ⟨s₁, -, hu'⟩ := (GlobalTheory.T.existsUnique_compatibleSection_expansion_integralFramedPoint E H Dw l Xo c T io y I P hT ϖ hϖ Q hQ F v hv xF h hl k hk hh').2 σ' hσ'
  obtain ⟨e, he, -⟩ := GlobalTheory.PtTie.exists_mulEquiv_ptTieF E H Dw l Xo c T io y.1 I P F xF hx
  have hxk : (e.symm b) ^ k = 1 := by rw [← map_pow, hmv.1, map_one]
  obtain ⟨f, hf, hsurj, -⟩ := hT F k hk
  obtain ⟨p, hp⟩ := hsurj _ hxk
  obtain ⟨w, hw⟩ : ∃ w : LB.Gen (LB.LinComb P.D.toPre.P.L (DegPre.lineφ P.D.toPre F p.g.b) (DegPre.lineε k)), w.IsGen :=
    ReciprocityTheory.ChartRestriction.G.H1.ClosedPointWeilPower.gen_local_linComb P.D.toPre.P.L P.D.toPre.P.isLB _ _
  obtain ⟨ζ, hζ, hfin⟩ := ReciprocityTheory.ChartRestriction.G.H1.finOrdExists_of_laws hL T.V P.D F k hk p w hw
  obtain ⟨Φ, hΦ⟩ := phiFun_of hL T.V (maximalIdeal T.V) P.D F k hk p w hw
  have h1 : PhiRel P.D.toPre F k p w s (Φ s) := (hΦ _ _).2 rfl
  have h2 : Fam.IsSmul P.D.toPre F ζ (Φ s) (ζ • Φ s) := (ReciprocityTheory.ChartRestriction.G.DVR.isSmul_iff _ _ _).2 rfl
  obtain ⟨u, t', ⟨m, hm, hum⟩, hut, ht'⟩ := GlobalTheory.T.symmetric_lift_acts_root_of_unity_on_expansions E H Dw l Xo c T io y.1 I P F xF hx k hk σ σ' hh hh' s (Φ s) (ζ • Φ s)
    (e.symm b) b p w ζ hσ hσ' hs hmv ((he _ _).2 (e.apply_symm_apply b).symm) ((hf _ _).2 hp.symm) hw hfin h1 h2
  have h4 := (h3 T.V ϖ hϖ P.D Q hQ F v hv k hk p w hw ζ hζ hfin s _ _ h1 h2 0).1 (hν σ s hσ hs)
  have h5 := NuGe.smul Q (zero_le_val_of_pow_eq_one v hm hum) hut h4
  rw [add_zero] at h5
  rw [hu' s' hs', ← hu' t' ht']
  exact h5
end GlobalTheory.PlaceInt
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.symmetric_torsion_translate_section_nu_nonneg : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (xF : Sp F ⟶ Xo.X) (h : ptO Xo xF ⟶ ptO Xo (xOf y)), h.left = spMap (algebraMap T.Fr F) → ∀ (k : ℕ) (b : ptO Xo xF ⟶ Xo.univ.t.G) (hh hh' : SecN Xo xF k), 1 ≤ k → Moves Xo b hh hh' → (∀ σ s, SecTieF I P F xF k σ hh → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0) → (∀ σ s, SecTieF I P F xF k σ hh' → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0) := by
  first | exact @GlobalTheory.PlaceInt.nuGe_zero_of_moves | exact GlobalTheory.PlaceInt.nuGe_zero_of_moves | (intros; apply GlobalTheory.PlaceInt.nuGe_zero_of_moves <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT exists_isPullSec)
namespace GlobalTheory.ReachRegular
set_option maxHeartbeats 1000000
theorem regular_of_reach : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ (k : ℕ) (F : SecN Xo (xOf y) k), Reach Xo (sOf1 y) k F → Regular C k F := by
  intro E _ _ _ H Dw l Xo c _ _ T io y C hC k F₀ hR
  obtain ⟨-, P, hP⟩ := hC
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible T.V
  have hQ : ∃ Q : P.D.toPre.X → ℤ, IsQ P.D.toPre ϖ Q := by
    choose Q hQ using exists_QVal hϖ P.D
    exact ⟨Q, hQ⟩
  obtain ⟨Q, hQ⟩ := hQ
  have hch : CharZero T.Fr := charZero_of_injective_ringHom io.injective
  obtain ⟨F, _, _, _, _, _, _, v, hv, -⟩ := GlobalTheory.ClosedValuedField.exists_field_over_cdvr T ϖ hϖ hch
  let xF : Sp F ⟶ Xo.X := spMap (algebraMap T.Fr F) ≫ xOf y
  let h : ptO Xo xF ⟶ ptO Xo (xOf y) := Over.homMk (spMap (algebraMap T.Fr F)) rfl
  have hh : h.left = spMap (algebraMap T.Fr F) := rfl
  have main : 1 ≤ k ∧ ∀ G : SecN Xo xF k,
      IsPullSec Xo.univ.t.G Xo.univ.t.PP.L ((k : ℕ) : ℤ) (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) F₀ G →
      ∀ σ s, SecTieF C.I P F xF k σ G → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0 := by
    induction hR with
    | base => exact ⟨le_rfl, GlobalTheory.T.generator_section_expansion_nu_nonneg E H Dw l Xo c T io y C.I P hP ϖ hϖ Q hQ F v hv xF h hh⟩
    | pull k N k' a F₁ F₂ _ hk hN ha hk' hp ih =>
      refine ⟨hk' ▸ Nat.mul_pos ih.1 hN.pos, fun G hG => ?_⟩
      obtain ⟨G₁, hG₁⟩ := exists_isPullSec Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) F₁
      exact GlobalTheory.T.normalised_pullback_section_nu_nonneg E H Dw l Xo c T io y C.I P hP ϖ hϖ Q hQ F v hv xF h hh k N k' a G₁ G hk hN.pos ha hk'
        (isNormPull_baseChange _ h _ _ _ hp hG₁ hG) (ih.2 G₁ hG₁)
    | move k b F₁ F₂ _ hm ih =>
      refine ⟨ih.1, fun G hG => ?_⟩
      obtain ⟨G₁, hG₁⟩ := exists_isPullSec Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) F₁
      exact GlobalTheory.T.symmetric_torsion_translate_section_nu_nonneg E H Dw l Xo c T io y C.I P hP ϖ hϖ Q hQ F v hv xF h hh k (h ≫ b) G₁ G ih.1
        (isSymAct_baseChange _ h _ b hm hG₁ hG) (ih.2 G₁ hG₁)
  obtain ⟨G, hG⟩ := exists_isPullSec Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) F₀
  exact GlobalTheory.T.section_regular_on_model_of_nu_nonneg E H Dw l Xo c T io y C.I P hP ϖ hϖ Q hQ F v hv xF h hh k F₀ G main.1 hG (main.2 G hG)
end GlobalTheory.ReachRegular
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GoodThetaBound
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GoodPts
theorem theta_value_bounded : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)] (nab : NabV Xo c), IsNab Xo c nab → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (n d N : ℕ) (La : GenLat E n) (w : (Fin n → LevQ Dw l) → c.F) (P : MvPolynomial (LtN Dw n) c.F) (v : T.Fr), Good y → La.Unimod → La.TrivAt l.M → La.LevOK N l.M → (∀ q, InV T (io (w q))) → P ∈ harmK Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun _ => 1) → P.IsHomogeneous d → (∀ m, InV T (io (P.coeff m))) → (letI := io.toAlgebra; thLaValAt Xo c nab w La N P y.1 v) → InV T (((La.mIdx N (Dw.p + Dw.q) * Nat.card (Fin n → LevQ Dw l) : ℕ) : T.Fr) * ((2 * NumberField.discr E * N : ℤ) : T.Fr) ^ d * v) := by
  intro E _ _ _ H Dw l Xo c _ nab hnab T io y n d N La w P v hy hU hT hL hw hP hd hc hv
  obtain ⟨T', iT, e, y', C, ⟨he, hval, φ, hφ, hmap⟩, hC, hrat⟩ :=
    exists_ext hnab.1 y hy (N ^ 2) (pow_pos hL.1.pos 2)
  letI := io.toAlgebra
  letI := (iT.comp io).toAlgebra
  obtain ⟨z, tp, F, hz, hg, ht, hF⟩ :=
    (GlobalTheory.RatData.exists_thetaVal_data E H Dw l Xo c T'.Fr y'.1).2 n La N hU hL hrat
  have key := GlobalTheory.HarmonicAny.map_shortValAt nab hnab La N hU hT hL P hP w 1 φ y.1 y'.1 hmap z tp F hz hg ht hF v hv
  have hφv : φ v = iT v := congrArg (fun g : T.Fr →+* T'.Fr => g v) hφ
  choose f hf using fun q i b => (GlobalTheory.RegularGerm.regular_germ E H Dw l Xo c hnab.1 T' _ y' C hC.1 (N ^ 2) _).1
    (GlobalTheory.ReachRegular.regular_of_reach E H Dw l Xo c hnab.1 T' _ y' C hC (N ^ 2) _
      (reach_of_isUUOver hL.1 (GlobalTheory.PlaceInt.sOf1 y') ((hz i).1 b)
        (root_pow_sq _ hL.2.1 _ (ht q b).1) (hF q i b)))
  have hb := fun q i => hv_bound nab hnab y' C (N ^ 2) n d _ (f q i) (hf q i) P hP hd
    (fun m => (inV_of_ext iT he hval).2 (hc m))
  have hcast := (GlobalTheory.PlaceInt.hv_linear E H Dw l Xo c hnab.1 nab hnab T'.Fr y'.1 n P).2.2 N
  haveI := GlobalTheory.ShortAtField.finite_levQ Dw l
  haveI := Fintype.ofFinite (Fin n → LevQ Dw l)
  haveI : CharZero T'.Fr := algebraRat.charZero _
  rw [← inV_of_ext iT he hval, map_mul, map_mul, map_pow, map_natCast, map_intCast, ← hφv, key]
  simp only [map_mul, map_inv₀, map_one, map_natCast, map_pow]
  have hcases : P.totalDegree = d ∨ (∑ᶠ q : Fin n → LevQ Dw l, algebraMap c.F T'.Fr (w q) *
      ∑ i, ∑ m ∈ P.support, algebraMap c.F T'.Fr (P.coeff m) *
        ∏ b, nab y'.1 ((N : ℤ) ^ 2) (F q i b) (colOf m b)) = 0 := by
    by_cases h0 : P = 0
    · right
      subst h0
      simp
    · exact Or.inl (hd.totalDegree h0)
  obtain ⟨ε, hε⟩ := scalar_cases (La.mIdx N (Dw.p + Dw.q)) (Nat.card (Fin n → LevQ Dw l)) N d P.totalDegree
    (NumberField.discr E) _ hcases
  rw [hε]
  refine Subring.mul_mem _ (natCast_mem _ ε) ?_
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Subring.sum_mem _ fun q _ => ?_
  rw [mul_left_comm, Finset.mul_sum]
  refine Subring.mul_mem _ ((inV_of_ext iT he hval).2 (hw q)) (Subring.sum_mem _ fun i _ => ?_)
  rw [hcast (F q i)]
  exact hb q i
end GlobalTheory.GoodThetaBound
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GoodPts
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)] (nab : NabV Xo c), IsNab Xo c nab → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (n d N : ℕ) (La : GenLat E n) (w : (Fin n → LevQ Dw l) → c.F) (P : MvPolynomial (LtN Dw n) c.F) (v : T.Fr), Good y → La.Unimod → La.TrivAt l.M → La.LevOK N l.M → (∀ q, InV T (io (w q))) → P ∈ harmK Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun _ => 1) → P.IsHomogeneous d → (∀ m, InV T (io (P.coeff m))) → (letI := io.toAlgebra; thLaValAt Xo c nab w La N P y.1 v) → InV T (((La.mIdx N (Dw.p + Dw.q) * Nat.card (Fin n → LevQ Dw l) : ℕ) : T.Fr) * ((2 * NumberField.discr E * N : ℤ) : T.Fr) ^ d * v) := by
  first | exact @GlobalTheory.GoodThetaBound.theta_value_bounded | exact GlobalTheory.GoodThetaBound.theta_value_bounded | (intros; apply GlobalTheory.GoodThetaBound.theta_value_bounded <;> assumption)
