-- Prove2me | solution 1 for GlobalTheory.CompHS.IsoOver.bijective_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:05:01.553003+00:00
-- url     : https://prove2.me/submissions/92664ff3-18ac-44e8-95b7-394499d1abb1

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Theorems.hex_09.hex_ba.Thm_GlobalTheory_CompHS_IsoOver_bijective
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_HermTools_IsExtension_basis_apply
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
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
import Theorems.hex_be.hex_85.Thm_GlobalTheory_Vanishing_H0_germ_apply
import Theorems.hex_33.hex_57.Thm_GlobalTheory_Vanishing_ProdChart_mulEquiv_apply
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_00.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_11.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_germ_pull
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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0
open GlobalTheory.Adelic (cutIdeal mem_support_cutIdeal)
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable {p : Y ⟶ Sp k} {P B N : LB Y} {O O' : Y.Opens}
namespace GlobalTheory.CompHS
namespace IsoOver
theorem _root_.solution {r : T ⟶ Y} (h : IsoOver r O) (hB : B.IsLB) {W : T.Opens} (e : W ≤ r ⁻¹ᵁ O)
    (e' : r ⁻¹ᵁ O ≤ W) : Function.Bijective (H0.pull (p := p) (B := B) r e) := by
  obtain rfl := le_antisymm e e'
  have extY : ∀ f g : H0 p B O, (∀ i, f.loc i = g.loc i) → f = g := fun f g hfg => Subtype.ext (funext hfg)
  have extT : ∀ f g : H0 (r ≫ p) (B.pull r) (r ⁻¹ᵁ O), (∀ i, f.loc i = g.loc i) → f = g :=
    fun f g hfg => Subtype.ext (funext hfg)
  have hle : ∀ i : B.ι, r ⁻¹ᵁ O ⊓ (B.pull r).U (pIdx B r i) ≤ r ⁻¹ᵁ (O ⊓ B.U i) :=
    fun i z hz => ⟨hz.1, mem_pIdx.1 hz.2⟩
  have hge : ∀ i : B.ι, r ⁻¹ᵁ (O ⊓ B.U i) ≤ r ⁻¹ᵁ O ⊓ (B.pull r).U (pIdx B r i) :=
    fun i z hz => ⟨hz.1, mem_pIdx.2 hz.2⟩
  have bij : ∀ i : B.ι, Function.Bijective (r.appLE (O ⊓ B.U i) _ (hle i)).hom := fun i =>
    h.bijective inf_le_left (hle i) (hge i)
  have hloc : ∀ (f : H0 p B O) (i : B.ι), (H0.pull r e f).loc (pIdx B r i) =
      (r.appLE (O ⊓ B.U i) _ (hle i)).hom (f.loc i) := by
    intro f i
    refine fun_ext_ger fun z hz => ?_
    rw [ger_appLE]
    refine (germ_apply (pIdx B r i) z hz.1 hz.2 (H0.pull r e f)).symm.trans ?_
    refine (germ_pull r e (pIdx B r i) z hz.1 hz.2 f).trans ?_
    exact congrArg _ (germ_apply i (r z) _ _ f)
  refine ⟨fun f g hfg => extY f g fun i => (bij i).1 ?_, fun g => ?_⟩
  · rw [← hloc, ← hloc, hfg]
  choose a ha using fun i => (bij i).2 (g.loc (pIdx B r i))
  have hg : ∀ (i : B.ι) (z : T) (hz : z ∈ r ⁻¹ᵁ O) (hzi : z ∈ (B.pull r).U (pIdx B r i)),
      (r.stalkMap z).hom (ger (r z) (show r z ∈ O ⊓ B.U i from ⟨hz, mem_pIdx.1 hzi⟩) (a i)) =
        germ (pIdx B r i) z hz hzi g := by
    intro i z hz hzi
    refine (ger_appLE r (hle i) z ⟨hz, hzi⟩ (a i)).symm.trans ?_
    rw [ha i]
    exact (germ_apply _ _ _ _ g).symm
  obtain ⟨f, hf⟩ := exists_of_germs (p := p) (O := O) hB (fun i => O ⊓ B.U i) id (fun _ => inf_le_left)
    (fun _ => inf_le_right) (fun y hy => (exists_chart hB y).imp fun _ hi => ⟨hy, hi⟩) a
    (fun y i i' hy hy' => by
      let V2 : Y.Opens := O ⊓ B.U i ⊓ B.U i'
      have l1 : V2 ≤ O ⊓ B.U i := fun x hx => hx.1
      have l2 : V2 ≤ B.U i ⊓ B.U i' := fun x hx => ⟨hx.1.2, hx.2⟩
      have l3 : V2 ≤ O ⊓ B.U i' := fun x hx => ⟨hx.1.1, hx.2⟩
      let F : Γ(Y, V2) := resG Y l1 (a i) - resG Y l2 (B.g i i').val * resG Y l3 (a i')
      have gF : ∀ x (hx : x ∈ V2), ger x hx F =
          ger x (l1 hx) (a i) - ger x (l2 hx) (B.g i i').val * ger x (l3 hx) (a i') := by
        intro x hx
        simp only [F, map_sub, map_mul, ger_resG]
      have hF : F = 0 := by
        apply (h.bijective (V := V2) (fun x hx => hx.1.1) le_rfl le_rfl).1
        rw [map_zero]
        refine fun_ext_ger fun z hz => ?_
        rw [ger_appLE, map_zero]
        refine (congrArg (r.stalkMap z).hom (gF (r z) hz)).trans ?_
        rw [map_sub, map_mul]
        have hz1 : z ∈ r ⁻¹ᵁ O := hz.1.1
        have hzi : z ∈ (B.pull r).U (pIdx B r i) := mem_pIdx.2 hz.1.2
        have hzi' : z ∈ (B.pull r).U (pIdx B r i') := mem_pIdx.2 hz.2
        have E1 := hg i z hz1 hzi
        have E2 := hg i' z hz1 hzi'
        have E3 := germ_change (p := r ≫ p) (pIdx B r i) (pIdx B r i') z hz1 hzi hzi' g
        have E6 : ((tr (B.pull r) z (pIdx B r i) (pIdx B r i') : T.presheaf.stalk z)) =
            (r.stalkMap z).hom (ger (r z) (l2 hz) (B.g i i').val) := by
          have E4 := congrArg Units.val (tr_pull B r z hzi hzi')
          rw [Units.coe_map] at E4
          rw [E4]
          exact congrArg (fun x => (r.stalkMap z).hom x) (val_tr B (r z) (l2 hz))
        linear_combination E1 + E3 + germ (pIdx B r i') z hz1 hzi' g * E6 -
          (r.stalkMap z).hom (ger (r z) (l2 hz) (B.g i i').val) * E2
      have e0 := gF y ⟨hy, hy'.2⟩
      rw [hF, map_zero] at e0
      show ger y hy (a i) = (tr B y i i' : Y.presheaf.stalk y) * ger y hy' (a i')
      rw [val_tr B y (l2 ⟨hy, hy'.2⟩)]
      exact (sub_eq_zero.1 e0.symm))
  have hfa : ∀ i, f.loc i = a i := fun i => fun_ext_ger fun y hy =>
    (germ_apply i y hy.1 hy.2 f).symm.trans (hf i y hy)
  refine ⟨f, extT _ _ fun j => ?_⟩
  show (H0.pull r e f).loc (pIdx B r (j PUnit.unit)) = g.loc (pIdx B r (j PUnit.unit))
  rw [hloc, hfa, ha]
end IsoOver
end GlobalTheory.CompHS
