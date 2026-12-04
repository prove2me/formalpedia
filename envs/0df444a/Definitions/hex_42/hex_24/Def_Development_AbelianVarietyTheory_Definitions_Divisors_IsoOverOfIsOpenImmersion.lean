-- Prove2me | Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:43:13.887313+00:00
-- url     : https://prove2.me/theorems/42247756-cb19-5013-8dff-4a40a89e72e3
-- title:
--   Iso Over Of Is Open Immersion
-- statement:
--   Definitions and structural lemmas for Iso Over Of Is Open Immersion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsoOverOfIsOpenImmersion.lean

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_e1.hex_2b.Thm_GlobalTheory_Adelic_projSys_isVariety
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_e5.hex_1d.Thm_GlobalTheory_AmpleModel_coord_ne_top
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_6e.hex_06.Thm_GlobalTheory_Cartier_ext_germ
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_HermTools_IsExtension_basis_apply
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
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
import Theorems.hex_be.hex_85.Thm_GlobalTheory_Vanishing_H0_germ_apply
import Theorems.hex_33.hex_57.Thm_GlobalTheory_Vanishing_ProdChart_mulEquiv_apply
import Theorems.hex_c3.hex_15.Thm_GlobalTheory_Vanishing_isUnit_ger_iff
import Theorems.hex_90.hex_70.Thm_GlobalTheory_Vanishing_mem_ideal_iff_ger
import Theorems.hex_4f.hex_b0.Thm_GlobalTheory_Vanishing_stalkId_cutIdeal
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
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_00.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_11.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_germ_pull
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
namespace GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0
open GlobalTheory.Adelic (cutIdeal mem_support_cutIdeal)
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
theorem memTop (y : Y) : y ∈ (⊤ : Y.Opens) := by
  simp
section Division
variable {p : Y ⟶ Sp k} {P B N : LB Y} {O O' : Y.Opens}
def Regular (f : H0 p P O) : Prop := ∀ y hy i hi, germ i y hy hi f ∈ nonZeroDivisors (Y.presheaf.stalk y)
theorem Regular.injective_mul {τ : H0 p P O} (hτ : Regular τ) (C : ProdChart P B N) :
    Function.Injective (C.mul τ) := by
  refine (injective_iff_map_eq_zero (C.mul τ)).2 fun f hf => ?_
  refine ext_germ fun y hy => ?_
  obtain ⟨t, ha, hb, hc⟩ := C.cover y
  refine ⟨C.b t, hb, ?_⟩
  have e := C.germ_mul τ f t y hy ha hb hc
  rw [hf, map_zero] at e
  rw [map_zero]
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff (hτ y hy (C.a t) ha)).1 e.symm
theorem Regular.exists_mul_eq {τ : H0 p P O} (hτ : Regular τ) (C : ProdChart P B N) (g : H0 p N O)
    (h : ∀ t y hy ha hc, y ∈ B.U (C.b t) → germ (C.a t) y hy ha τ ∣ germ (C.c t) y hy hc g) :
    ∃ f, C.mul τ f = g := by
  classical
  have key : ∀ y : O, ∃ (t : C.τ) (V : Y.Opens) (u : Γ(Y, V)) (_ : (y : Y) ∈ V)
      (hV : V ≤ O ⊓ (P.U (C.a t) ⊓ B.U (C.b t) ⊓ N.U (C.c t))),
      ∀ z (hz : z ∈ V), germ (C.c t) z (hV hz).1 (hV hz).2.2 g =
        germ (C.a t) z (hV hz).1 (hV hz).2.1.1 τ * ger z hz u := by
    rintro ⟨y, hy⟩
    obtain ⟨t, ha, hb, hc⟩ := C.cover y
    obtain ⟨q, hq⟩ := h t y hy ha hc hb
    obtain ⟨U, hyU, s, hs⟩ := Y.presheaf.germ_exist q
    let V0 : Y.Opens := (O ⊓ (P.U (C.a t) ⊓ B.U (C.b t) ⊓ N.U (C.c t))) ⊓ U
    have hy0 : y ∈ V0 := ⟨⟨hy, ⟨ha, hb⟩, hc⟩, hyU⟩
    have h1 : V0 ≤ O ⊓ N.U (C.c t) := fun z hz => ⟨hz.1.1, hz.1.2.2⟩
    have h2 : V0 ≤ O ⊓ P.U (C.a t) := fun z hz => ⟨hz.1.1, hz.1.2.1.1⟩
    have h3 : V0 ≤ U := fun z hz => hz.2
    let A : Γ(Y, V0) := resG Y h1 (g.loc (C.c t)) - resG Y h2 (τ.loc (C.a t)) * resG Y h3 s
    have gA : ∀ z (hz : z ∈ V0), ger z hz A = germ (C.c t) z (h1 hz).1 (h1 hz).2 g -
        germ (C.a t) z (h2 hz).1 (h2 hz).2 τ * ger z (h3 hz) s := by
      intro z hz
      simp only [A, map_sub, map_mul, ger_resG, germ_apply]
    have hA : ger y hy0 A = ger y hy0 0 := by
      rw [gA, map_zero, hq]
      have : ger y (h3 hy0) s = q := hs
      rw [this, sub_self]
    obtain ⟨V1, hyV1, i1, i2, hV1⟩ := Y.presheaf.germ_eq y hy0 hy0 A 0 hA
    have hle : V1 ≤ V0 := i1.le
    refine ⟨t, V1, resG Y (hle.trans h3) s, hyV1, fun z hz => (hle hz).1, fun z hz => ?_⟩
    have e0 : ger z (hle hz) A = 0 := by
      have e1 : ger z hz (Y.presheaf.map i1.op A) = ger z hz (Y.presheaf.map i2.op 0) := congrArg _ hV1
      rw [map_zero] at e1
      erw [ger_resG] at e1
      simpa using e1
    rw [gA, sub_eq_zero] at e0
    rw [e0, ger_resG]
  choose t V u hyV hV hu using key
  obtain ⟨f, hf⟩ := exists_of_germs (p := p) (O := O) C.isLB₂ V (fun s => C.b (t s))
    (fun s _ hz => (hV s hz).1) (fun s _ hz => (hV s hz).2.1.2) (fun y hy => ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩) u
    (fun z s s' h h' => by
      have hn := hτ z (hV s h).1 (C.a (t s)) (hV s h).2.1.1
      have E1 := germ_change (p := p) (C.c (t s)) (C.c (t s')) z (hV s h).1 (hV s h).2.2 (hV s' h').2.2 g
      have E2 := germ_change (p := p) (C.a (t s)) (C.a (t s')) z (hV s h).1 (hV s h).2.1.1 (hV s' h').2.1.1 τ
      have R := congrArg Units.val (C.rule z (t s) (t s') ⟨(hV s h).2.1.1, (hV s h).2.1.2, (hV s h).2.2⟩
        ⟨(hV s' h').2.1.1, (hV s' h').2.1.2, (hV s' h').2.2⟩)
      rw [Units.val_mul] at R
      have h1 := hu s z h
      have h2 := hu s' z h'
      have key : germ (C.a (t s)) z (hV s h).1 (hV s h).2.1.1 τ *
          (ger z h (u s) - (tr B z (C.b (t s)) (C.b (t s')) : Y.presheaf.stalk z) * ger z h' (u s')) = 0 := by
        linear_combination (-1 : Y.presheaf.stalk z) * h1 + E1 + (tr N z (C.c (t s)) (C.c (t s')) : Y.presheaf.stalk z) * h2 +
          (germ (C.a (t s')) z (hV s' h').1 (hV s' h').2.1.1 τ * ger z h' (u s')) * R -
          ((tr B z (C.b (t s)) (C.b (t s')) : Y.presheaf.stalk z) * ger z h' (u s')) * E2
      exact sub_eq_zero.1 ((mul_left_mem_nonZeroDivisors_eq_zero_iff hn).1 key))
  refine ⟨f, C.sec_ext fun t' y hy ha hb hc => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : O, s = ⟨y, hy⟩ := ⟨_, rfl⟩
  have hz : y ∈ V s := hs ▸ hyV ⟨y, hy⟩
  have E1 := germ_change (p := p) (C.c t') (C.c (t s)) y hy hc (hV s hz).2.2 g
  have E2 := germ_change (p := p) (C.a t') (C.a (t s)) y hy ha (hV s hz).2.1.1 τ
  have E3 := germ_change (p := p) (C.b t') (C.b (t s)) y hy hb (hV s hz).2.1.2 f
  have E4 := hf s y hz
  have R := congrArg Units.val (C.rule y t' (t s) ⟨ha, hb, hc⟩ ⟨(hV s hz).2.1.1, (hV s hz).2.1.2, (hV s hz).2.2⟩)
  rw [Units.val_mul] at R
  have h1 := hu s y hz
  rw [C.germ_mul _ _ t' y hy ha hb hc]
  linear_combination germ (C.b t') y hy hb f * E2 +
    ((tr P y (C.a t') (C.a (t s)) : Y.presheaf.stalk y) * germ (C.a (t s)) y (hV s hz).1 (hV s hz).2.1.1 τ) * E3 +
    ((tr P y (C.a t') (C.a (t s)) : Y.presheaf.stalk y) * germ (C.a (t s)) y (hV s hz).1 (hV s hz).2.1.1 τ *
      (tr B y (C.b t') (C.b (t s)) : Y.presheaf.stalk y)) * E4 - E1 -
    (tr N y (C.c t') (C.c (t s)) : Y.presheaf.stalk y) * h1 -
    (germ (C.a (t s)) y (hV s hz).1 (hV s hz).2.1.1 τ * ger y hz (u s)) * R
def IsoOver (r : T ⟶ Y) (O : Y.Opens) : Prop := ∀ V ≤ O, IsIso (r.app V)
def pIdx (B : LB Y) (r : T ⟶ Y) (i : B.ι) : (B.pull r).ι := fun _ => i
theorem mem_pIdx {r : T ⟶ Y} {i : B.ι} {z : T} : z ∈ (B.pull r).U (pIdx B r i) ↔ r z ∈ B.U i := by
  exact mem_pull
def toSec (f : H0 p B ⊤) : B.Sec := (Equiv.ofBijective _ (bijective_ofSec_top (p := p) (B := B))).symm f
@[simp] theorem ofSec_toSec (f : H0 p B ⊤) : ofSec p ⊤ (toSec f) = f := by
  exact (Equiv.ofBijective _ (bijective_ofSec_top (p := p) (B := B))).apply_symm_apply f
theorem ger_toSec (f : H0 p B ⊤) (i : B.ι) (y : Y) (hi : y ∈ B.U i) :
    ger y hi ((toSec f).f i) = germ i y (memTop y) hi f := by
  rw [← germ_ofSec (p := p) i y (memTop y) hi, ofSec_toSec]
end Division
structure Common {Λ : Type} [AddCommGroup Λ] (B : Λ → LB Y) where

  isLB : ∀ a, (B a).IsLB

  J : Type

  U : J → Y.Opens

  cover : ∀ y, ∃ j, y ∈ U j

  idx : ∀ a, J → (B a).ι

  mem : ∀ a j y, y ∈ (B a).U (idx a j) ↔ y ∈ U j

  add : ∀ a b y j j', y ∈ U j → y ∈ U j' → tr (B (a + b)) y (idx _ j) (idx _ j') =
    tr (B a) y (idx _ j) (idx _ j') * tr (B b) y (idx _ j) (idx _ j')
namespace Common
variable {Λ Λ' : Type} [AddCommGroup Λ] [AddCommGroup Λ'] {B : Λ → LB Y} (C : Common B)
abbrev θ (a : Λ) (y : Y) (j j' : C.J) : (Y.presheaf.stalk y)ˣ := tr (B a) y (C.idx a j) (C.idx a j')
theorem nsmul (a : Λ) (n : ℕ) {y : Y} {j j' : C.J} (h : y ∈ C.U j) (h' : y ∈ C.U j') :
    C.θ (n • a) y j j' = C.θ a y j j' ^ n := by
  induction n with
  | zero =>
    have e := C.add 0 0 y j j' h h'
    rw [add_zero] at e
    rw [zero_nsmul, pow_zero]
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  | succ n ih =>
    rw [succ_nsmul, pow_succ, ← ih]
    exact C.add (n • a) a y j j' h h'
def pull (r : T ⟶ Y) : Common fun a => (B a).pull r where
  isLB a := LB.isLB_pull (C.isLB a) r
  J := C.J
  U j := r ⁻¹ᵁ C.U j
  cover z := C.cover (r z)
  idx a j := pIdx (B a) r (C.idx a j)
  mem a j z := mem_pIdx.trans (C.mem a j (r z))
  add a b z j j' h h' := by
    rw [tr_pull _ r z (mem_pIdx.2 ((C.mem _ _ _).2 h)) (mem_pIdx.2 ((C.mem _ _ _).2 h')),
      tr_pull _ r z (mem_pIdx.2 ((C.mem _ _ _).2 h)) (mem_pIdx.2 ((C.mem _ _ _).2 h')),
      tr_pull _ r z (mem_pIdx.2 ((C.mem _ _ _).2 h)) (mem_pIdx.2 ((C.mem _ _ _).2 h')), ← map_mul]
    exact congrArg _ (C.add a b (r z) j j' h h')
def comap (f : Λ' → Λ) (hf : ∀ a b, f (a + b) = f a + f b) : Common fun a => B (f a) where
  isLB a := C.isLB (f a)
  J := C.J
  U := C.U
  cover := C.cover
  idx a := C.idx (f a)
  mem a := C.mem (f a)
  add a b y j j' h h' := (congrArg (fun x => C.θ x y j j') (hf a b)).trans (C.add _ _ y j j' h h')
def powers {L : LB Y} (hL : L.IsLB) : Common (lbZPow L) where
  isLB := Twist.isLB_lbZPow hL
  J := L.ι
  U := L.U
  cover := exists_chart hL
  idx _ j _ := j
  mem _ _ _ := mem_zpow_U
  add a b y j j' h h' := by
    rw [tr_zpow L _ y (mem_zpow_U.2 h) (mem_zpow_U.2 h'), tr_zpow L _ y (mem_zpow_U.2 h) (mem_zpow_U.2 h'),
      tr_zpow L _ y (mem_zpow_U.2 h) (mem_zpow_U.2 h'), zpow_add]
abbrev addChart {a b s : Λ} (h : a + b = s) : ProdChart (B a) (B b) (B s) where
  isLB₁ := C.isLB a
  isLB₂ := C.isLB b
  isLB₃ := C.isLB s
  τ := C.J
  a := C.idx a
  b := C.idx b
  c := C.idx s
  cover y := (C.cover y).imp fun _ hj => ⟨(C.mem _ _ _).2 hj, (C.mem _ _ _).2 hj, (C.mem _ _ _).2 hj⟩
  rule y j j' e e' := h ▸ C.add a b y j j' ((C.mem _ _ _).1 e.1) ((C.mem _ _ _).1 e'.1)
variable {K P P₂ : LB Y}
abbrev canChart (hK : K.IsLB) {a b s : Λ} (h : a + b = s) : ProdChart (LB.div K (B a)) (B s) (tens K (B b)) where
  isLB₁ := LB.isLB_div hK (C.isLB a)
  isLB₂ := C.isLB s
  isLB₃ := isLB_tens hK (C.isLB b)
  τ := K.ι × C.J
  a t := (t.1, C.idx a t.2)
  b t := C.idx s t.2
  c t := (t.1, C.idx b t.2)
  cover y := let ⟨i, hi⟩ := exists_chart hK y; let ⟨j, hj⟩ := C.cover y
    ⟨(i, j), ⟨hi, (C.mem _ _ _).2 hj⟩, (C.mem _ _ _).2 hj, hi, (C.mem _ _ _).2 hj⟩
  rule y t t' e e' := by
    subst h
    rw [tr_tens K _ y e.2.2 e'.2.2, tr_div K _ y e.1 e'.1,
      C.add a b y t.2 t'.2 ((C.mem _ _ _).1 e.2.1) ((C.mem _ _ _).1 e'.2.1), mul_assoc, inv_mul_cancel_left]
abbrev poleChart (hK : K.IsLB) (hP : P.IsLB) {a b s : Λ} {n : ℕ} (h : b + n • a = s) :
    ProdChart (lbZPow P n) (tw (tens K (B b)) (LB.div (B a) P) n) (tens K (B s)) where
  isLB₁ := Twist.isLB_lbZPow hP n
  isLB₂ := isLB_tw (isLB_tens hK (C.isLB b)) (LB.isLB_div (C.isLB a) hP) n
  isLB₃ := isLB_tens hK (C.isLB s)
  τ := K.ι × C.J × P.ι
  a t _ := t.2.2
  b t := twIdx (M := tens K (B b)) (L := LB.div (B a) P) n (t.1, C.idx b t.2.1) (C.idx a t.2.1, t.2.2)
  c t := (t.1, C.idx s t.2.1)
  cover y := let ⟨i, hi⟩ := exists_chart hK y; let ⟨j, hj⟩ := C.cover y; let ⟨m, hm⟩ := exists_chart hP y
    ⟨(i, j, m), mem_zpow_U.2 hm, mem_tw_U.2 ⟨⟨hi, (C.mem _ _ _).2 hj⟩, (C.mem _ _ _).2 hj, hm⟩,
      hi, (C.mem _ _ _).2 hj⟩
  rule y t t' e e' := by
    subst h
    have h₁ := (C.mem _ _ _).1 e.2.2.2
    have h₂ := (C.mem _ _ _).1 e'.2.2.2
    have := C.nsmul a n h₁ h₂
    rw [tr_tens K _ y e.2.2 e'.2.2, tr_tw y e.2.1 e'.2.1, tr_zpow P n y e.1 e'.1,
      tr_tens K _ y (mem_tw_U.1 e.2.1).1 (mem_tw_U.1 e'.2.1).1,
      tr_div _ P y (mem_tw_U.1 e.2.1).2 (mem_tw_U.1 e'.2.1).2, C.add _ _ y _ _ h₁ h₂]
    rw [θ] at this
    rw [this, zpow_natCast, zpow_natCast, mul_pow, inv_pow, mul_left_comm (_ ^ n), mul_left_comm (_ ^ n),
      mul_inv_cancel, mul_one, mul_assoc]
abbrev effChart (hP : P.IsLB) (hP₂ : P₂.IsLB) {a b s : Λ} {n : ℕ} (h : b + n • a = s) :
    ProdChart P₂ (lbZPow P n) (LB.div (B s) (tw (LB.div (B b) P₂) (LB.div (B a) P) n)) where
  isLB₁ := hP₂
  isLB₂ := Twist.isLB_lbZPow hP n
  isLB₃ := LB.isLB_div (C.isLB s) (isLB_tw (LB.isLB_div (C.isLB b) hP₂) (LB.isLB_div (C.isLB a) hP) n)
  τ := P₂.ι × C.J × P.ι
  a t := t.1
  b t _ := t.2.2
  c t := (C.idx s t.2.1,
    twIdx (M := LB.div (B b) P₂) (L := LB.div (B a) P) n (C.idx b t.2.1, t.1) (C.idx a t.2.1, t.2.2))
  cover y := let ⟨i, hi⟩ := exists_chart hP₂ y; let ⟨j, hj⟩ := C.cover y; let ⟨m, hm⟩ := exists_chart hP y
    ⟨(i, j, m), hi, mem_zpow_U.2 hm, (C.mem _ _ _).2 hj,
      mem_tw_U.2 ⟨⟨(C.mem _ _ _).2 hj, hi⟩, (C.mem _ _ _).2 hj, hm⟩⟩
  rule y t t' e e' := by
    subst h
    have h₁ := (C.mem _ _ _).1 e.2.2.1
    have h₂ := (C.mem _ _ _).1 e'.2.2.1
    have := C.nsmul a n h₁ h₂
    rw [tr_div _ _ y e.2.2 e'.2.2, tr_tw y e.2.2.2 e'.2.2.2, tr_zpow P n y e.2.1 e'.2.1,
      tr_div _ P₂ y (mem_tw_U.1 e.2.2.2).1 (mem_tw_U.1 e'.2.2.2).1,
      tr_div _ P y (mem_tw_U.1 e.2.2.2).2 (mem_tw_U.1 e'.2.2.2).2, C.add _ _ y _ _ h₁ h₂]
    rw [θ] at this
    rw [this, zpow_natCast, zpow_natCast, mul_pow, inv_pow, mul_mul_mul_comm (tr (B b) y _ _), mul_inv,
      mul_inv_cancel_left, mul_inv, inv_inv, inv_inv]
end Common
abbrev divChart {B P : LB Y} (hB : B.IsLB) (hP : P.IsLB) : ProdChart P (LB.div B P) B where
  isLB₁ := hP
  isLB₂ := LB.isLB_div hB hP
  isLB₃ := hB
  τ := B.ι × P.ι
  a t := t.2
  b t := t
  c t := t.1
  cover y := let ⟨i, hi⟩ := exists_chart hB y; let ⟨j, hj⟩ := exists_chart hP y
    ⟨(i, j), hj, ⟨hi, hj⟩, hi⟩
  rule y _ _ e e' := by rw [tr_div B P y e.2.1 e'.2.1, mul_left_comm, mul_inv_cancel, mul_one]
section Base
variable {p : Y ⟶ Sp k} {B : LB Y} (hB : B.IsLB)
theorem ideal_ext_stalk {I I' : Y.IdealSheafData} (h : ∀ y, stalkId I y = stalkId I' y) : I = I' := by
  ext U a
  rw [mem_ideal_iff_ger I U a, mem_ideal_iff_ger I' U a]
  simp only [h]
def baseIdeal (W : Submodule k (H0 p B ⊤)) : Y.IdealSheafData := cutIdeal hB fun s : W => toSec s.1
theorem stalkId_baseIdeal (W : Submodule k (H0 p B ⊤)) (i : B.ι) (y : Y) (hi : y ∈ B.U i) :
    stalkId (baseIdeal hB W) y = Ideal.span (Set.range fun s : W => germ i y (memTop y) hi s.1) := by
  rw [baseIdeal, stalkId_cutIdeal hB _ i y hi]
  congr 2
  funext s
  exact ger_toSec s.1 i y hi
theorem baseIdeal_span {ι : Type} (v : ι → B.Sec) :
    baseIdeal hB (Submodule.span k (Set.range fun i => ofSec p ⊤ (v i))) = cutIdeal hB v := by
  refine ideal_ext_stalk fun y => ?_
  obtain ⟨j, hj⟩ := exists_chart hB y
  rw [stalkId_baseIdeal hB _ j y hj, stalkId_cutIdeal hB v j y hj]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    show germ j y (memTop y) hj s ∈ _
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Ideal.subset_span ⟨i, (germ_ofSec j y (memTop y) hj (v i)).symm⟩
    | zero => rw [map_zero]; exact Ideal.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
    | smul c a _ ha => rw [germ_smul]; exact Ideal.mul_mem_left _ _ ha
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨⟨ofSec p ⊤ (v i), Submodule.subset_span ⟨i, rfl⟩⟩, germ_ofSec j y (memTop y) hj (v i)⟩
theorem stalkId_comap_baseIdeal (W : Submodule k (H0 p B ⊤)) (r : T ⟶ Y) (j : (B.pull r).ι) (z : T)
    (hj : z ∈ (B.pull r).U j) : stalkId ((baseIdeal hB W).comap r) z =
      Ideal.span (Set.range fun s : W => germ j z (memTop z) hj (H0.pull r le_top s.1)) := by
  have e := eq_comap_of_stalk (I := baseIdeal hB W) (I' := cutIdeal (LB.isLB_pull hB r) fun s : W => secPull (toSec s.1) r)
    (φ := r) (fun z => stalkId_cutIdeal_secPull hB _ z)
  rw [← e, stalkId_cutIdeal _ _ j z hj]
  congr 2
  funext s
  refine (secGer_chartSec (chartPullPull B r) (fun s : W => toSec s.1) j z hj s).trans ?_
  refine Eq.trans ?_ (germ_pull r le_top j z (memTop z) hj s.1).symm
  congr 1
  exact ger_toSec s.1 _ _ _
structure Cartier (I : Y.IdealSheafData) where

  P : LB Y

  isLB : P.IsLB

  t : P.Sec

  reg : ∀ i y hi, ger y hi (t.f i) ∈ nonZeroDivisors (Y.presheaf.stalk y)

  cut : cutIdeal isLB (fun _ : Unit => t) = I
namespace Cartier
def ofSec [IsIntegral Y] {P : LB Y} (hP : P.IsLB) (t : P.Sec) {y₀ : Y} (ht : y₀ ∈ nonzeroLocus t) :
    Cartier (cutIdeal hP fun _ : Unit => t) where
  P := P
  isLB := hP
  t := t
  reg i y hi := mem_nonZeroDivisors_of_ne_zero fun e => by
    have h₀ : t.f i = 0 := germ_injective_of_isIntegral Y y hi (e.trans (map_zero _).symm)
    obtain ⟨z, hz, hz'⟩ := nonempty_preirreducible_inter (P.U i).isOpen (nonzeroLocus t).isOpen ⟨y, hi⟩ ⟨y₀, ht⟩
    have := (isUnit_ger_iff t hz).2 hz'
    rw [h₀, map_zero] at this
    exact not_isUnit_zero this
  cut := rfl
variable {I : Y.IdealSheafData} (Δ : Cartier I)
theorem stalkId_eq (i : Δ.P.ι) (y : Y) (hi : y ∈ Δ.P.U i) : stalkId I y = Ideal.span {ger y hi (Δ.t.f i)} := by
  have e := stalkId_cutIdeal Δ.isLB (fun _ : Unit => Δ.t) i y hi
  rw [Δ.cut] at e
  rw [e]
  exact congrArg Ideal.span Set.range_const
theorem regular (p : Y ⟶ Sp k) (O : Y.Opens) : Regular (H0.ofSec p O Δ.t) := by
  intro y hy i hi
  rw [germ_ofSec]
  exact Δ.reg i y hi
def pow (n : ℕ) : (lbZPow Δ.P n).Sec := secToPow Δ.t n
end Cartier
variable {hB} {W : Submodule k (H0 p B ⊤)} {r : T ⟶ Y} (Δ : Cartier ((baseIdeal hB W).comap r))
namespace Cartier
abbrev moving : LB T := LB.div (B.pull r) Δ.P
def incl (O : T.Opens) : H0 (r ≫ p) Δ.moving O →ₗ[k] H0 (r ≫ p) (B.pull r) O :=
  (divChart (LB.isLB_pull hB r) Δ.isLB).mul (H0.ofSec _ O Δ.t)
theorem incl_injective (O : T.Opens) : Function.Injective (Δ.incl O) := by
  exact Regular.injective_mul (Δ.regular _ O) _
theorem pull_mem_range (w : W) : H0.pull r le_top w.1 ∈ LinearMap.range (Δ.incl ⊤) := by
  obtain ⟨f, hf⟩ := Regular.exists_mul_eq (Δ.regular _ ⊤) (divChart (LB.isLB_pull hB r) Δ.isLB) (H0.pull r le_top w.1)
    (fun t' z hz ha hc _ => by
      rw [germ_ofSec, ← Ideal.mem_span_singleton, ← Δ.stalkId_eq t'.2 z ha, stalkId_comap_baseIdeal hB W r t'.1 z hc]
      exact Ideal.subset_span ⟨w, rfl⟩)
  exact ⟨f, hf⟩
def lift : W →ₗ[k] H0 (r ≫ p) Δ.moving ⊤ :=
  (LinearEquiv.ofInjective _ (Δ.incl_injective ⊤)).symm.toLinearMap ∘ₗ
    (H0.pull r le_top ∘ₗ W.subtype).codRestrict _ Δ.pull_mem_range
end Cartier
end Base
structure Modif (p : Y ⟶ Sp k) (U : Y.Opens) (D : ℕ) where

  X : Scheme.{0}

  σ : X ⟶ Y

  smooth : SmoothOfRelativeDimension D (σ ≫ p)

  proj : IsProjOver (σ ≫ p)

  iso : IsIso (σ ∣_ U)

  dense : Dense ((σ ⁻¹ᵁ U : X.Opens) : Set X)
namespace Modif
variable {p : Y ⟶ Sp k} {U : Y.Opens} {D : ℕ}
def refl (hs : SmoothOfRelativeDimension D p) (hp : IsProjOver p) (hd : Dense (U : Set Y)) : Modif p U D where
  X := Y
  σ := 𝟙 Y
  smooth := by rwa [Category.id_comp]
  proj := by rwa [Category.id_comp]
  iso := inferInstance
  dense := hd
variable (M : Modif p U D)
abbrev str : M.X ⟶ Sp k := M.σ ≫ p
abbrev opn : M.X.Opens := M.σ ⁻¹ᵁ U
instance : SmoothOfRelativeDimension D M.str := M.smooth
def trans (M' : Modif M.str M.opn D) : Modif p U D where
  X := M'.X
  σ := M'.σ ≫ M.σ
  smooth := by rw [Category.assoc]; exact M'.smooth
  proj := by rw [Category.assoc]; exact M'.proj
  iso := by
    rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ M'.iso M.iso
  dense := M'.dense
end Modif
example : ∃ (W : Submodule ℚ (H0 (PSpace.str ℚ 1) (ProjSpace.O1 ℚ 1) ⊤))
    (M : Modif (PSpace.str ℚ 1) (ProjSpace.chart ℚ 1 1) 1)
    (Δ : Cartier ((baseIdeal (ProjSpace.O1_isLB ℚ 1) W).comap M.σ)), nonzeroLocus Δ.t = M.opn ∧ M.opn ≠ ⊤ := by
  have hv := Adelic.projSys.isVariety ℚ 1 le_rfl
  have : IsIntegral (PSpace ℚ 1) := hv.isIntegral
  have hg := Adelic.projSys.gen_mem ℚ 1 1
  have e := ProjSpace.nonzeroLocus_coord ℚ 1 1
  let M := Modif.refl hv.smooth hv.proj ((ProjSpace.chart ℚ 1 1).isOpen.dense ⟨_, hg⟩)
  let Δ := Cartier.ofSec (ProjSpace.O1_isLB ℚ 1) (ProjSpace.coord ℚ 1 1) (e.ge hg)
  exact ⟨_, M, { Δ with cut := (baseIdeal_span _ _).symm.trans (Scheme.IdealSheafData.comap_id _).symm }, e,
    fun h => AmpleModel.coord_ne_top ℚ (e.trans h)⟩
end GlobalTheory.CompHS


