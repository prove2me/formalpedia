-- Prove2me | Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:02:55.693023+00:00
-- url     : https://prove2.me/theorems/78df6564-2a48-5b7b-aa69-45d359338cd1
-- title:
--   Has Bounded Poles Global Data
-- statement:
--   Definitions and structural lemmas for Has Bounded Poles Global Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasBoundedPolesGlobalData.lean

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_a0.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentPullChart
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_d7.hex_97.Thm_GlobalTheory_Adelic_IndepBaseChange_indep_baseChange
import Theorems.hex_63.hex_94.Thm_GlobalTheory_Adelic_projSys_basePointFree
import Theorems.hex_de.hex_d2.Thm_GlobalTheory_Adelic_projSys_birational
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_43.hex_01.Thm_GlobalTheory_Adelic_projSys_indep
import Theorems.hex_e1.hex_2b.Thm_GlobalTheory_Adelic_projSys_isVariety
import Theorems.hex_0c.hex_ce.Thm_GlobalTheory_Adelic_projSys_noContract
import Theorems.hex_a5.hex_8a.Thm_GlobalTheory_Adelic_projTuple_spans
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_e5.hex_1d.Thm_GlobalTheory_AmpleModel_coord_ne_top
import Theorems.hex_99.hex_91.Thm_GlobalTheory_CanonLB_isLB_adj
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_22.hex_fb.Thm_GlobalTheory_CechPic_cls_tens
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_35.hex_db.Thm_GlobalTheory_CxPts_compactSpace
import Theorems.hex_32.hex_87.Thm_GlobalTheory_CxPts_secondCountableTopology_of_isProjOver
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_HermTools_IsExtension_basis_apply
import Theorems.hex_7b.hex_1c.Thm_GlobalTheory_HermTools_IsFull_extLat
import Theorems.hex_6f.hex_23.Thm_GlobalTheory_HermTools_IsFull_finiteDimensional
import Theorems.hex_17.hex_a2.Thm_GlobalTheory_HermTools_IsFull_latRank_eq
import Theorems.hex_4c.hex_6b.Thm_GlobalTheory_HermTools_isConjInv_extend
import Theorems.hex_91.hex_a6.Thm_GlobalTheory_HermTools_isConjInv_ofBasis
import Theorems.hex_c8.hex_a3.Thm_GlobalTheory_HermTools_isExtension_extMap
import Theorems.hex_a5.hex_a9.Thm_GlobalTheory_HermTools_isFull_span
import Theorems.hex_18.hex_61.Thm_GlobalTheory_HermTools_nrm_ofBasis
import Theorems.hex_ea.hex_dc.Thm_GlobalTheory_IsBig_of_cls_eq
import Theorems.hex_04.hex_a7.Thm_GlobalTheory_IsBig_of_cls_eq_add
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_fe.hex_19.Thm_GlobalTheory_IsNef_of_cls_eq
import Theorems.hex_53.hex_e4.Thm_GlobalTheory_IsPsEff_of_cls_eq
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b5.hex_eb.Thm_GlobalTheory_Points_PtsOver_compactSpace
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_Points_PtsOver_secondCountableTopology
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_ProjSpace_isPullback_baseChange
import Theorems.hex_46.hex_54.Thm_GlobalTheory_ProjSpace_isUnit_jacSec_coord
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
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
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_d4.hex_ae.Thm_GlobalTheory_Vanishing_H0_bijective_ofSec_top
import Theorems.hex_33.hex_57.Thm_GlobalTheory_Vanishing_ProdChart_mulEquiv_apply
import Theorems.hex_da.hex_53.Thm_GlobalTheory_Vanishing_VanishesTo_pullChart
import Theorems.hex_6c.hex_d1.Thm_GlobalTheory_Vanishing_finite_top
import Theorems.hex_9c.hex_85.Thm_GlobalTheory_Vanishing_isExtension_pullChart_top
import Theorems.hex_c3.hex_15.Thm_GlobalTheory_Vanishing_isUnit_ger_iff
import Theorems.hex_17.hex_23.Thm_GlobalTheory_Vanishing_linearIndependent_pullChart
import Theorems.hex_a6.hex_73.Thm_GlobalTheory_Vanishing_range_restr_le_polar
import Theorems.hex_bd.hex_65.Thm_GlobalTheory_Vanishing_restr_injective
import Theorems.hex_5e.hex_8b.Thm_GlobalTheory_Vanishing_restr_pullChart
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_of_lbIso
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_26.hex_82.Thm_GlobalTheory_isIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_97.hex_24.Thm_GlobalTheory_nonzeroLocus_chartSec
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_nonzeroLocus_secToPow
import Theorems.hex_d5.hex_87.Thm_GlobalTheory_nonzeroLocus_secZero
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_72.hex_0a.Thm_P2M_GlobalTheory_Adelic_projSys_algebra__eq_ad6fee4cbd79
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermTools.IsExtension.basis_apply
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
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
attribute [local simp] GlobalTheory.Vanishing.ProdChart.mulEquiv_apply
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


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open scoped ENNReal
namespace GlobalTheory.Adelic
variable {F : Type} [Field F] [NumberField F]
theorem LinSys.IsVariety.isIntegral {k : Type} [Field k] {S : LinSys k} (h : S.IsVariety) : IsIntegral S.Y :=
  have := h.smooth
  have := h.conn
  have : Smooth S.str := SmoothOfRelativeDimension.smooth S.D _
  isIntegral_of_smooth_of_geometricallyConnected S.str
namespace HermSys
variable (T : HermSys F)
def weight (hb : T.BasePointFree) (hh : T.Hermitian) (σ : F →+* ℂ) : Weight T.str σ T.L :=
  Weight.fsBasis T.str σ T.isLB T.b hb (T.A σ) (hh σ)
abbrev withBundle (L : LB T.Y) (hL : L.IsLB) {N n : ℕ} (b : Fin N → L.Sec) (w : Matrix (Fin N) (Fin n) F)
    (A : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) : HermSys F :=
  { Y := T.Y, str := T.str, D := T.D, L := L, isLB := hL, N := N, b := b, n := n, w := w, A := A, abelian₂ := T.abelian₂ }
variable {T} (E : Type) [Field E] [NumberField E] [Algebra F E]
theorem IsAlgebraicData.baseChange (h : T.IsAlgebraicData) : (T.baseChange E).IsAlgebraicData := by
  refine ⟨h.variety.baseChange E, IndepBaseChange.indep_baseChange F E _ h.indep, ?_, h.bpf.baseChange E⟩
  have key : ∀ u ∈ Submodule.span F (Set.range T.w.col), (fun j => algebraMap F E (u j)) ∈
      Submodule.span E (Set.range (T.w.map (algebraMap F E)).col) := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem _ h => obtain ⟨k, rfl⟩ := h; exact Submodule.subset_span ⟨k, rfl⟩
    | zero => simp only [Pi.zero_apply, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => simp only [Pi.add_apply, map_add]; exact add_mem ha hb
    | smul c a _ ha => simp only [Pi.smul_apply, smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ ha
  refine top_le_iff.1 fun (u : Fin T.N → E) _ => ?_
  rw [pi_eq_sum_univ' u]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  exact (funext fun j => by simp [Pi.single_apply] : (fun j => algebraMap F E (Pi.single (M := fun _ => F) k 1 j)) =
    Pi.single k 1) ▸ key (Pi.single k 1) (h.spans.ge trivial)
end HermSys
namespace Tuple
variable (T : Tuple F) (E : Type) [Field E] [NumberField E] [Algebra F E]
def baseChange : Tuple E where
  toHermSys := T.toHermSys.baseChange E
  bd := ⟨T.bcFst E ⁻¹' T.bd, T.bd.isClosed.preimage (T.bcFst E).continuous⟩
  j₀ := T.j₀
  th := GlobalTheory.chartSec (chartPullZPow (GlobalTheory.chartPullPull T.L (T.bcFst E)) T.j₀) T.th
variable {T} in

theorem IsGeometric.baseChange (h : T.IsGeometric) : (T.baseChange E).IsGeometric := by
  refine ⟨h.alg.baseChange E, fun e => h.bd_ne (top_le_iff.1 fun y _ => ?_)⟩
  have : Surjective (spMap (algebraMap F E)) := ⟨Function.surjective_to_subsingleton _⟩
  have : Surjective (T.bcFst E) := MorphismProperty.of_isPullback (T.isPullback_baseChange E).flip this
  obtain ⟨z, rfl⟩ := (T.bcFst E).surjective y
  exact e.ge (Set.mem_univ z)
variable {T} in

theorem IsGeometric.nonempty_U (h : T.IsGeometric) : (T.U : Set T.Y).Nonempty :=
  Set.nonempty_compl.2 fun e => h.bd_ne (Closeds.ext e)
end Tuple
end GlobalTheory.Adelic
namespace GlobalTheory.HilbertSamuel
open GlobalTheory.Adelic
structure Geo (F : Type) [Field F] [NumberField F] extends Tuple F where

  geom : toTuple.IsGeometric

  herm : toTuple.Hermitian

  conj : toTuple.ConjInvariant

  K : @CanonLB _ _ _ str D geom.alg.variety.smooth

  L₂ : LB Y

  isLB₂ : L₂.IsLB

  N₂ : ℕ

  b₂ : Fin N₂ → L₂.Sec

  n₂ : ℕ

  w₂ : Matrix (Fin N₂) (Fin n₂) F

  A₂ : (F →+* ℂ) → Matrix (Fin N₂) (Fin N₂) ℂ

  alg₂ : (toTuple.withBundle L₂ isLB₂ b₂ w₂ A₂).IsAlgebraicData

  herm₂ : (toTuple.withBundle L₂ isLB₂ b₂ w₂ A₂).Hermitian

  conj₂ : (toTuple.withBundle L₂ isLB₂ b₂ w₂ A₂).ConjInvariant

  LA : LB Y

  isLBA : LA.IsLB

  e : (LB.div LA (tw L₂ L D)).Sec

  U_le : toTuple.U ≤ nonzeroLocus e
namespace Geo
variable {F : Type} [Field F] [NumberField F] (G : Geo F)
instance smooth : SmoothOfRelativeDimension G.D G.str := G.geom.alg.variety.smooth
instance isIntegral : IsIntegral G.Y := G.geom.alg.variety.isIntegral
instance compactSpace (σ : F →+* ℂ) : CompactSpace (CxPts G.str σ) := CxPts.compactSpace σ G.geom.alg.variety.proj
instance secondCountableTopology (σ : F →+* ℂ) : SecondCountableTopology (CxPts G.str σ) :=
  secondCountableTopology_of_isProjOver σ G.geom.alg.variety.proj
abbrev second : HermSys F := G.withBundle G.L₂ G.isLB₂ G.b₂ G.w₂ G.A₂
def φ (σ : F →+* ℂ) : Weight G.str σ G.L := G.weight G.geom.alg.bpf G.herm σ
def φ₂ (σ : F →+* ℂ) : Weight G.str σ G.L₂ := G.second.weight G.alg₂.bpf G.herm₂ σ
def φTw (m : ℤ) (σ : F →+* ℂ) : Weight G.str σ (tw G.L₂ G.L m) := (G.φ₂ σ).tens ((G.φ σ).zpow m)
abbrev adj (j : ℕ) : LB G.Y := tw (tens G.K.bundle G.LA) G.L j
abbrev adj₂ (j : ℕ) : LB G.Y := tw (tens G.K.bundle G.L₂) G.L (j + G.D)
theorem isLB_adj (j : ℕ) : (G.adj j).IsLB := isLB_tw (isLB_tens G.K.isLB G.isLBA) G.isLB j
abbrev Sec (j : ℕ) : Type := H0 G.str (G.adj j) G.U
def global (j : ℕ) : Submodule F (G.Sec j) := LinearMap.range (H0.restr le_top)
theorem restr_injective (B : LB G.Y) : Function.Injective (H0.restr le_top : H0 G.str B ⊤ → H0 G.str B G.U) :=
  Vanishing.restr_injective _ G.geom.nonempty_U
instance finiteDimensional_global (j : ℕ) : FiniteDimensional F (G.global j) :=
  have := finite_top G.geom.alg.variety.proj (G.isLB_adj j)
  LinearMap.finiteDimensional_range _
def mulW (j : ℕ) : (Fin G.N → F) →ₗ[F] G.Sec j →ₗ[F] G.Sec (j + 1) :=
  (oneChart (isLB_tens G.K.isLB G.isLBA) G.isLB (Nat.cast_succ j).symm).mul ∘ₗ
    Fintype.linearCombination F fun k => H0.ofSec G.str G.U (G.b k)
def mulE (j : ℕ) : H0 G.str (G.adj₂ j) ⊤ →ₗ[F] G.Sec j :=
  H0.restr le_top ∘ₗ Vanishing.mulE G.K G.isLB G.isLBA G.isLB₂ G.e rfl
theorem mulE_mem_global (j : ℕ) (f : H0 G.str (G.adj₂ j) ⊤) : G.mulE j f ∈ G.global j := ⟨_, rfl⟩
def sqInt (j : ℕ) (σ : F →+* ℂ) (f : (G.adj₂ j).ι → CxPts G.str σ → ℂ) : ℝ≥0∞ :=
  (AnRead.all G.str σ G.D).topInt G.K (G.φTw (j + G.D) σ) (assocVal f)
variable (s : Fin G.D → Fin G.N → F)
abbrev sec : Fin G.D → G.L.Sec := fun i => G.comb (s i)
abbrev ideal : G.Y.IdealSheafData := cutIdeal G.isLB (G.sec s)
structure IsGood : Prop where

  finite : IsFinite ((G.ideal s).subschemeι ≫ G.str)

  etale : Etale ((G.ideal s).subschemeι ≫ G.str)

  inU : SuppIn G.U (G.ideal s)
abbrev SecOn (j : ℕ) : Type := sectionsOnClosedSubscheme G.str (tw G.L₂ G.L j) (G.ideal s)
variable {G s} (hs : G.IsGood s)
include hs in

theorem IsGood.suppIn_e : SuppIn (nonzeroLocus G.e) (G.ideal s) := fun y hy => G.U_le (hs.inU y hy)
def IsGood.res (j : ℕ) : G.Sec j →ₗ[F] G.SecOn s j :=
  Res G.K G.isLB G.isLBA G.isLB₂ (G.sec s) hs.etale j G.e hs.suppIn_e hs.inU
def IsGood.sym {a j l : ℕ} (h : j + a = l) (V : Submodule F (G.Sec l)) :
    Fil (G.ideal s) a V →ₗ[F] SymTarget G.str G.L₂ G.isLB (G.sec s) a j :=
  Vanishing.sym G.K G.isLB G.isLBA G.isLB₂ (G.sec s) hs.etale G.e hs.suppIn_e hs.inU
    ((Nat.cast_add j a).symm.trans (congrArg _ h)) V
def weightOn (s : Fin G.D → Fin G.N → F) (j : ℕ) (σ : F →+* ℂ) :
    Weight ((G.ideal s).subschemeι ≫ G.str) σ ((tw G.L₂ G.L j).pull (G.ideal s).subschemeι) :=
  (G.φTw j σ).pull _ rfl
def IsGood.normOn (j : ℕ) : HermFam F (G.SecOn s j) := pointHerm hs.finite hs.etale (weightOn s j)
variable (G) (E : Type) [Field E] [NumberField E] [Algebra F E]
def baseChange : Geo E where
  toTuple := G.toTuple.baseChange E
  geom := G.geom.baseChange E
  herm _ := G.herm _
  conj τ := G.conj (τ.comp (algebraMap F E))
  K := @CanonLB.baseChange _ _ _ _ _ _ _ _ _ _ _ G.smooth (G.geom.baseChange E).alg.variety.smooth
    (G.isPullback_baseChange E) G.K
  L₂ := G.L₂.pull (G.bcFst E)
  isLB₂ := LB.isLB_pull G.isLB₂ _
  N₂ := G.N₂
  b₂ j := secPull (G.b₂ j) _
  n₂ := G.n₂
  w₂ := G.w₂.map (algebraMap F E)
  A₂ τ := G.A₂ (τ.comp (algebraMap F E))
  alg₂ := G.alg₂.baseChange E
  herm₂ _ := G.herm₂ _
  conj₂ τ := G.conj₂ (τ.comp (algebraMap F E))
  LA := G.LA.pull (G.bcFst E)
  isLBA := LB.isLB_pull G.isLBA _
  e := GlobalTheory.chartSec (chartPullQuot (GlobalTheory.chartPullPull _ _)
    (chartPullTwist (GlobalTheory.chartPullPull _ _) (GlobalTheory.chartPullPull _ _) _)) G.e
  U_le y hy := (nonzeroLocus_chartSec _ G.e fun z _ _ => exists_chart (LB.isLB_div (LB.isLB_pull G.isLBA _)
    (isLB_tw (LB.isLB_pull G.isLB₂ _) (LB.isLB_pull G.isLB _) _)) z).ge (G.U_le hy)
def fst : (G.baseChange E).Y ⟶ G.Y := G.bcFst E
theorem isPullback_fst : IsPullback (G.fst E) (G.baseChange E).str G.str (spMap (algebraMap F E)) :=
  G.isPullback_baseChange E
def chartAdj (j : ℕ) : ChartPull ((G.baseChange E).adj j) (G.adj j) (G.fst E) :=
  chartPullTwist (chartPullTens (GlobalTheory.chartPullPull G.K.bundle _) (GlobalTheory.chartPullPull G.LA _)) (GlobalTheory.chartPullPull G.L _) j
def toExt (j : ℕ) : G.Sec j →ₛₗ[algebraMap F E] (G.baseChange E).Sec j :=
  pullChart (G.chartAdj E j) (G.isPullback_fst E).w le_rfl
theorem linearIndependent_toExt (j n : ℕ) (v : Fin n → G.Sec j) (hv : LinearIndependent F v) :
    LinearIndependent E fun i => G.toExt E j (v i) :=
  linearIndependent_pullChart (G.isPullback_fst E) (G.isLB_adj j) ((G.baseChange E).isLB_adj j) _ _ le_rfl hv
theorem extSpace_global (j : ℕ) : extSpace (G.toExt E j) (G.global j) = (G.baseChange E).global j := by
  have h := (isExtension_pullChart_top (G.isPullback_fst E) (G.isLB_adj j) ((G.baseChange E).isLB_adj j)
    (G.chartAdj E j) G.geom.alg.variety.proj (G.baseChange E).geom.alg.variety.proj).span
  refine Eq.symm ((LinearMap.range_eq_map _).trans ((congrArg _ h.symm).trans ((Submodule.map_span _ _).trans
    (congrArg _ ?_))))
  rw [global, LinearMap.coe_range, ← Set.range_comp, ← Set.range_comp]
  exact congrArg _ (funext fun f => restr_pullChart _ _ _ _ _ _ f)
end Geo
structure Data (F : Type) [Field F] [NumberField F] extends Geo F where

  T : ℕ

  le_T : D + 1 ≤ T

  V : ∀ j : ℕ, Submodule F (toGeo.Sec j)

  global_le : ∀ j ≤ T, toGeo.global j ≤ V j

  V_zero : V 0 = toGeo.global 0

  M : ∀ j, Submodule (𝓞 F) (V j)

  full : ∀ j, IsFull (M j)

  nm : ∀ j, HermFam F (V j)

  conjInv : ∀ j, (nm j).IsConjInv

  beta : ℝ

  LamD : ℝ

  LamT : ℝ

  J : ℝ

  one_le_beta : 1 ≤ beta

  one_le_LamD : 1 ≤ LamD

  one_le_LamT : 1 ≤ LamT
namespace Geo
variable {F : Type} [Field F] [NumberField F] (G : Geo F)
structure Positivity : Prop where

  bir : G.IsBirationalOffBoundary

  nef : IsNef F G.LA

  big : IsBig F G.LA
def logRho (C h : ℝ) : ℝ := Real.log G.abelian₂ + C * Real.log (G.theta h)
def rho (C h : ℝ) : ℝ := Real.exp (G.logRho C h)
def g : ℝ := ((G.D : ℝ) + 1) * (Real.log G.n + 1) / 2 + 1
def Ra (a : ℕ) : ℕ := (a + G.D - 1).choose (G.D - 1)
def globalData (T : ℕ) (hT : G.D + 1 ≤ T) : Data F where
  toGeo := G
  T := T
  le_T := hT
  V := G.global
  global_le _ _ := le_rfl
  V_zero := rfl
  M j := Submodule.span (𝓞 F) (Set.range (Module.finBasis F (G.global j)))
  full _ := isFull_span _
  nm j := ofBasis (Module.finBasis F (G.global j))
  conjInv _ := isConjInv_ofBasis _
  beta := 1
  LamD := 1
  LamT := 1
  J := 1
  one_le_beta := le_rfl
  one_le_LamD := le_rfl
  one_le_LamT := le_rfl
end Geo
namespace Data
variable {F : Type} [Field F] [NumberField F] (X : Data F)
instance finiteDimensional (j : ℕ) : FiniteDimensional F (X.V j) := (X.full j).finiteDimensional
theorem latRank_M (j : ℕ) : latRank F (X.M j) = Module.finrank F (X.V j) := (X.full j).latRank_eq
def HasBoundedPoles : Prop :=
  ∀ j ≤ X.T, ∃ (P : LB X.Y) (hP : P.IsLB) (t : P.Sec) (ht : X.U ≤ nonzeroLocus t),
    X.V j ≤ polar X.str (X.adj j) hP (X.isLB_adj j) t ht
def inclE {j : ℕ} (hj : j ≤ X.T) : H0 X.str (X.adj₂ j) ⊤ →ₗ[F] X.V j :=
  (X.mulE j).codRestrict _ fun f => X.global_le j hj (X.mulE_mem_global j f)
def resLat {s : Fin X.D → Fin X.N → F} (hs : X.IsGood s) : Submodule (𝓞 F) (X.SecOn s 0) :=
  (X.M 0).map ((hs.res 0 ∘ₗ (X.V 0).subtype).restrictScalars (𝓞 F))
def degM (j : ℕ) : ℝ := deg (X.nm j) (X.M j)
section BaseChange
variable (E : Type) [Field E] [NumberField E] [Algebra F E]
theorem isExtension_extMap (j : ℕ) : IsExtension (extMap (X.toExt E j) (X.V j)) :=
  HermTools.isExtension_extMap _ (X.linearIndependent_toExt E j) _
def baseChange : Data E where
  toGeo := X.toGeo.baseChange E
  T := X.T
  le_T := X.le_T
  V j := extSpace (X.toExt E j) (X.V j)
  global_le j hj := (X.extSpace_global E j).ge.trans (Submodule.span_mono (Set.image_mono (X.global_le j hj)))
  V_zero := X.V_zero ▸ X.extSpace_global E 0
  M j := extLat (extMap (X.toExt E j) (X.V j)) (X.M j)
  full j := (X.full j).extLat (X.isExtension_extMap E j)
  nm j := extend (X.isExtension_extMap E j) (X.nm j)
  conjInv j := isConjInv_extend _ (X.conjInv j)
  beta := X.beta
  LamD := X.LamD
  LamT := X.LamT
  J := X.J
  one_le_beta := X.one_le_beta
  one_le_LamD := X.one_le_LamD
  one_le_LamT := X.one_le_LamT
def toExtV (j : ℕ) : X.V j →ₛₗ[algebraMap F E] (X.baseChange E).V j := extMap (X.toExt E j) (X.V j)
end BaseChange
def MulStable : Prop :=
  ∀ j < X.T, ∀ w ∈ X.lattice, ∀ f ∈ X.M j, ∃ g ∈ X.M (j + 1), (g : X.Sec (j + 1)) = X.mulW j w f
def MulBound (β : (F →+* ℂ) → ℝ) : Prop :=
  ∀ j < X.T, ∀ σ, ∀ w ∈ X.lattice, ∀ f ∈ X.M j, ∀ g : X.V (j + 1), (g : X.Sec (j + 1)) = X.mulW j w f →
    (X.nm (j + 1)).nrm σ g ≤ Real.sqrt (β σ) * X.normAt σ w * (X.nm j).nrm σ f
def MulBoundAt (σ : F →+* ℂ) (β : ℝ) : Prop :=
  ∀ j < X.T, ∀ (u : Fin X.N → ℂ) (m : ℕ) (c : Fin m → ℂ) (f : Fin m → X.V j) (g : Fin X.N × Fin m → X.V (j + 1)),
    (∀ k i, (g (k, i) : X.Sec (j + 1)) = X.mulW j (Pi.single k 1) (f i)) →
      cnrm (X.nm (j + 1)) σ (fun t => u t.1 * c t.2) g ≤ Real.sqrt β * frameNorm (X.A σ) u * cnrm (X.nm j) σ c f
def IntegralBound (β κ : (F →+* ℂ) → ℝ) : Prop :=
  ∀ j (hj : j ≤ X.T) σ (m : ℕ) (c : Fin m → ℂ) (f : Fin m → H0 X.str (X.adj₂ j) ⊤),
    csq (X.nm j) σ c (fun i => X.inclE hj (f i)) ≤
      κ σ * β σ ^ (X.D + j + 1) * (X.sqInt j σ (∑ i, c i • cval σ (f i))).toReal
def ShortFamily (j : ℕ) (Λ : ℝ) : Prop :=
  ∃ v : Fin (latRank F (X.M j)) → X.V j, (∀ i, v i ∈ X.M j) ∧ LinearIndependent F v ∧
    ∀ i σ, (X.nm j).nrm σ (v i) ≤ Λ
def ShortFamilyMean (j : ℕ) (Λ : ℝ) : Prop :=
  ∃ v : Fin (latRank F (X.M j)) → X.V j, (∀ i, v i ∈ X.M j) ∧ LinearIndependent F v ∧
    ∀ i, meanLog F (fun σ => (X.nm j).nrm σ (v i)) ≤ Real.log Λ
def ResidueDegree (J : ℝ) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (s : Fin X.D → Fin X.N → E),
    (∀ i, s i ∈ X.latticeOver E) → ∀ hs : (X.baseChange E).IsGood s,
      IsFull ((X.baseChange E).resLat hs) ∧
        -(X.del * J) - (X.D + 3) * X.cycleHeight E (X.linSection E s) ≤
          deg (hs.normOn 0) ((X.baseChange E).resLat hs)
structure Hyp : Prop where

  totallyComplex : IsTotallyComplex F

  pos : X.Positivity

  mulStable : X.MulStable

  mulBound : X.MulBound fun _ => X.beta

  integralBound : X.IntegralBound (fun _ => X.beta) fun _ => 1

  shortW : X.ShortGenerators

  shortD : X.ShortFamily X.D X.LamD

  shortT : X.ShortFamily X.T X.LamT

  residueDegree : X.ResidueDegree X.J
structure MeanHyp (β κ : (F →+* ℂ) → ℝ) : Prop where

  totallyComplex : IsTotallyComplex F

  beta_pos : ∀ σ, 0 < β σ

  kappa_pos : ∀ σ, 0 < κ σ

  log_beta : Real.log X.beta = max 0 (meanLog F β)

  pos : X.Positivity

  mulStable : X.MulStable

  mulBound : X.MulBound β

  integralBound : X.IntegralBound β κ

  shortW : X.ShortGenerators

  shortD : X.ShortFamilyMean X.D X.LamD

  shortT : X.ShortFamilyMean X.T X.LamT

  residueDegree : X.ResidueDegree X.J
def d : ℕ := latRank F (X.M X.T)
def a₀ : ℕ := X.T - X.D - 1
def R : ℕ := (X.T - 1).choose X.D
def z : ℝ := 1 - X.R * X.del / X.d
theorem d_eq_finrank : X.d = Module.finrank F (X.V X.T) := (X.full _).latRank_eq
variable {X}
end Data
theorem Geo.hasBoundedPoles_globalData {F : Type} [Field F] [NumberField F] (G : Geo F) {T : ℕ} (hT : G.D + 1 ≤ T) :
    (G.globalData T hT).HasBoundedPoles := fun _ _ =>
  ⟨_, LB.isLB_div G.isLBA (isLB_tw G.isLB₂ G.isLB _), G.e, G.U_le, range_restr_le_polar _ _ _ _⟩
theorem Geo.shortFamily_globalData {F : Type} [Field F] [NumberField F] (G : Geo F) {T : ℕ} (hT : G.D + 1 ≤ T)
    (j : ℕ) : (G.globalData T hT).ShortFamily j 1 := by
  have e := (G.globalData T hT).latRank_M j
  exact ⟨Module.finBasis F (G.global j) ∘ Fin.cast e,
    fun i => Submodule.subset_span (M := G.global j) ⟨_, rfl⟩,
    (Module.finBasis F (G.global j)).linearIndependent.comp _ (Fin.cast_injective e),
    fun i σ => (nrm_ofBasis _ σ _).le⟩
namespace Proj
open ProjSpace
variable (F : Type) [Field F] [NumberField F] (M : ℕ)
abbrev tuple : Tuple F where
  toLinSys := projSys F M
  n := M + 1
  w := 1
  A _ := 1
  abelian₂ := 1
  bd := (chart F M (Fin.last M)).compl
  j₀ := 1
  th := secToPow (coord F M (Fin.last M)) 1
theorem U_eq : (tuple F M).U = nonzeroLocus (coord F M (Fin.last M)) :=
  (Opens.compl_compl _).trans (nonzeroLocus_coord F M _).symm
theorem isAlgebraicData (hM : 1 ≤ M) : (tuple F M).IsAlgebraicData :=
  ⟨projSys.isVariety F M hM, projSys.indep F M, top_le_iff.1 fun u _ => by
    rw [pi_eq_sum_univ' u]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, funext fun j => ?_⟩)
    simp [Matrix.one_apply, Pi.single_apply], projSys.basePointFree F M⟩
abbrev bundleA : LB (PSpace F M) := tens (O1 F M) (tw (O1 F M) (O1 F M) M)
theorem isLB_bundleA : (bundleA F M).IsLB := isLB_tens (O1_isLB F M) (isLB_tw (O1_isLB F M) (O1_isLB F M) M)
theorem exists_e : ∃ e : (LB.div (bundleA F M) (tw (O1 F M) (O1 F M) M)).Sec,
    nonzeroLocus e = nonzeroLocus (coord F M (Fin.last M)) :=
  have h := isLB_tw (O1_isLB F M) (O1_isLB F M) M
  exists_sec_nonzeroLocus_eq_of_lbIso (LB.isLB_div (isLB_bundleA F M) h) (O1_isLB F M)
    ((cls_eq_iff (LB.isLB_div (isLB_bundleA F M) h) _).1 (by rw [cls_div (isLB_bundleA F M) h, cls_tens (O1_isLB F M) h, add_sub_cancel_right])) _
variable {M} (hM : 1 ≤ M)
def geo : Geo F where
  toTuple := tuple F M
  geom := ⟨isAlgebraicData F M hM, fun h => (h.ge (Set.mem_univ (projSys.gen F M))) (projSys.gen_mem F M _)⟩
  herm σ := by simp
  conj σ x := by simp [frameNorm]
  K := CanonLB.all _ _
  L₂ := O1 F M
  isLB₂ := O1_isLB F M
  N₂ := M + 1
  b₂ := coord F M
  n₂ := M + 1
  w₂ := 1
  A₂ _ := 1
  alg₂ := isAlgebraicData F M hM
  herm₂ σ := by simp
  conj₂ σ x := by simp [frameNorm]
  LA := bundleA F M
  isLBA := isLB_bundleA F M
  e := (exists_e F M).choose
  U_le := ((U_eq F M).trans (exists_e F M).choose_spec.symm).le
theorem hasNonzeroSec_pow (M n : ℕ) : HasNonzeroSec (lbPow (O1 F M) n) :=
  lineBundleHasNonzeroSection_of_globalSectionsDim_pos (k := F) (by rw [sectionDim_twistingSheaf_pow]; exact Nat.choose_pos (by omega))
theorem positivity : (geo F hM).Positivity := by
  have hl : nonzeroLocus (tuple F M).th = chart F M (Fin.last M) :=
    (nonzeroLocus_secToPow _ le_rfl).trans (nonzeroLocus_coord F M (Fin.last M))
  have := (geo F hM).isIntegral
  have hc : cls _ (isLB_bundleA F M) = cls _ (isLB_lbPow (O1_isLB F M) (M + 2)) := by
    rw [cls_tens (O1_isLB F M) (isLB_tw (O1_isLB F M) (O1_isLB F M) M),
      cls_tens (O1_isLB F M) (Twist.isLB_lbZPow (O1_isLB F M) M), cls_lbZPow (O1_isLB F M), cls_lbPow (O1_isLB F M)]
    module
  have key : IsNef F (bundleA F M) ∧ IsBig F (bundleA F M) :=
    ⟨((isNef_twistingSheaf F M).pow (isAmple_projective_O_one F M) _).of_cls_eq _ hc,
      (@IsBig.pow _ _ _ _ _ this _ (algebraMap_top_eq F M) (isProjOver_str F M) (isBig_twistingSheaf F M) _
        (by omega)).of_cls_eq _ hc⟩
  rw [← projSys.algebraΓ_eq] at key
  refine ⟨⟨projSys.birational F M, projSys.noContract F M _, le_rfl, fun h => ?_, fun y hy => hl ▸ hy⟩, key.1, key.2⟩
  have := hl.ge (projSys.gen_mem F M _)
  rw [show (tuple F M).th = 0 from h] at this
  exact nonzeroLocus_secZero.le this
omit hM in

theorem cls_adj {Y : Scheme.{0}} {K L : LB Y} (hK : K.IsLB) (hL : L.IsLB) (M j : ℕ) (h₁ h₂ h₃) :
    cls (tw (tens K (tens L (tw L L M))) L j) h₁ = cls (tens K (lbPow L (M + 1))) h₂ + cls (lbPow L (j + 1)) h₃ := by
  have h := isLB_tens hL (isLB_tw hL hL M)
  rw [cls_tens (isLB_tens hK h) (Twist.isLB_lbZPow hL j), cls_tens hK h, cls_tens hL (isLB_tw hL hL M),
    cls_tens hL (Twist.isLB_lbZPow hL M), cls_tens hK (isLB_lbPow hL _), cls_lbZPow hL, cls_lbZPow hL, cls_lbPow hL,
    cls_lbPow hL]
  module
theorem finrank_global_pos (j : ℕ) : 0 < Module.finrank F ((geo F hM).global j) := by
  have hO := O1_isLB F M
  let G := geo F hM
  obtain ⟨c, hc⟩ := exists_chart (G.K.isLB_adj hO (M + 1)) (projSys.gen F M)
  have h₁ : HasNonzeroSec (G.K.adj (O1 F M) (M + 1)) := ⟨G.K.jacSec (coord F M), sec_ne_zero_of_mem
    ((isUnit_ger_iff _ hc).1 ((@isUnit_jacSec_coord F _ M G.smooth G.K c).map _))⟩
  obtain ⟨s, hs⟩ := HasNonzeroSec.of_cls_eq_add (X := G.Y) h₁ (hasNonzeroSec_pow F M (j + 1)) (G.isLB_adj j)
    (G.K.isLB_adj hO _) (isLB_lbPow hO _) (cls_adj G.K.isLB hO M j _ _ _)
  refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, H0.ofSec _ ⊤ s, rfl⟩, fun h => hs ?_⟩
  exact H0.bijective_ofSec_top.1 ((G.restr_injective _ ((congrArg Subtype.val h).trans (map_zero _).symm)).trans
    (map_zero _).symm)
def data (T : ℕ) (hT : M + 1 ≤ T) : Data F := (geo F hM).globalData T hT
theorem d_pos (T : ℕ) (hT : M + 1 ≤ T) : 0 < (data F hM T hT).d :=
  (finrank_global_pos F hM T).trans_eq (data F hM T hT).d_eq_finrank.symm
end Proj
example : ∃ X : Data (CyclotomicField 4 ℚ), X.U ≠ ⊤ ∧ 0 < X.d ∧ X.Positivity ∧ X.HasBoundedPoles ∧
    X.ShortFamily X.D X.LamD ∧ X.ShortFamily X.T X.LamT :=
  ⟨Proj.data _ le_rfl 3 (by norm_num), fun h => AmpleModel.coord_ne_top _ ((Proj.U_eq _ 1).symm.trans h),
    Proj.d_pos _ le_rfl _ _, Proj.positivity _ le_rfl, Geo.hasBoundedPoles_globalData _ _, Geo.shortFamily_globalData _ _ _,
    Geo.shortFamily_globalData _ _ _⟩
example : (Proj.data ℚ one_le_two 5 (by norm_num)).a₀ = 2 ∧ (Proj.data ℚ one_le_two 5 (by norm_num)).R = 6 ∧
    (Proj.data ℚ one_le_two 5 (by norm_num)).Ra 2 = 3 := ⟨rfl, rfl, rfl⟩
example : (Proj.geo ℚ le_rfl).g = Real.log 2 + 2 := by
  change (((1 : ℕ) : ℝ) + 1) * (Real.log ((1 + 1 : ℕ) : ℝ) + 1) / 2 + 1 = _
  norm_num
  ring
end GlobalTheory.HilbertSamuel


