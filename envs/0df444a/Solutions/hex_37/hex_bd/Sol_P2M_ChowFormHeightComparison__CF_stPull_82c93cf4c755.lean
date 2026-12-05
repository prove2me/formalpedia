-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_stPull_82c93cf4c755
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T23:44:29.970478+00:00
-- url     : https://prove2.me/submissions/267e63f5-614f-4050-9f0a-79f5e3610c60

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_9d.hex_08.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ResGAppLE
import Theorems.hex_20.hex_d8.Thm_P2M_ChowFormHeightComparison__CF_PullbackComparison_resG_appLE_0b2108bba03f
import Theorems.hex_ed.hex_7d.Thm_P2M_ChowFormHeightComparison__CF_PullbackComparison_appLE_resG_e99ba0a3c342
import Theorems.hex_19.hex_b6.Thm_P2M_ChowFormHeightComparison__CF_PullbackComparison_algX_comp_f5139ff477c8
import Theorems.hex_4b.hex_a0.Thm_P2M_ChowFormHeightComparison__CF_PullbackComparison_surj_appLE_50288c523631
import Theorems.hex_13.hex_ef.Thm_P2M_ChowFormHeightComparison__CF_PullbackComparison_eval_appLE_7de5349f115c
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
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
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_bb.hex_db.Thm_GlobalTheory_chartSec_f
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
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
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
open PullbackComparison
namespace ChowFormHeightComparison₂.CF
theorem _root_.solution : StPull := by
  intro R _ Z Y p B m s i _ hE
  have hAR : ∀ {U U' : Z.Opens} {W : Y.Opens} (e : W ≤ i ⁻¹ᵁ U') (h : U' ≤ U) (a : Γ(Z, U)),
      (i.appLE U' W e).hom (resG Z h a) = (i.appLE U W (fun y hy => h (e hy))).hom a :=
    fun e h a => appLE_resG i e h _ a
  have hf : ∀ (t : B.Sec) (J : (B.pull i).ι), (GlobalTheory.secPull t i).f J =
      (i.appLE (B.U (J PUnit.unit)) ((B.pull i).U J) (GlobalTheory.LB.pull_U i J).le).hom (t.f (J PUnit.unit)) := by
    intro t J
    simp only [GlobalTheory.secPull, GlobalTheory.chartSec_f]
    rfl
  refine ⟨⟨LB.isLB_pull hE.isLB i, ?_, ?_⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro y _
    have h : i y ∈ ⨆ k, nonzeroLocus (s k) := by rw [hE.cover]; trivial
    rw [TopologicalSpace.Opens.mem_iSup] at h ⊢
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [GlobalTheory.nonzeroLocus_secPull]; exact hk⟩
  · intro k
    obtain ⟨hAff, t, hsurj, hrel⟩ := hE.chart k
    have hV : nonzeroLocus (GlobalTheory.secPull (s k) i) = i ⁻¹ᵁ nonzeroLocus (s k) := GlobalTheory.nonzeroLocus_secPull _ _
    refine ⟨by rw [hV]; exact hAff.preimage i, fun j => (i.appLE _ _ hV.le).hom (t j), ?_, ?_⟩
    · have hcomp : eval₂Hom (algX (i ≫ p) (nonzeroLocus (GlobalTheory.secPull (s k) i)))
          (fun j => (i.appLE _ _ hV.le).hom (t j)) =
          (i.appLE _ _ hV.le).hom.comp (eval₂Hom (algX p (nonzeroLocus (s k))) t) := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
          exact algX_comp i p hV.le a
        · intro j
          simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      rw [hcomp]
      exact (surj_appLE i hAff hV).comp hsurj
    · intro j J
      have hle : nonzeroLocus (GlobalTheory.secPull (s k) i) ⊓ (B.pull i).U J ≤
          i ⁻¹ᵁ (nonzeroLocus (s k) ⊓ B.U (J PUnit.unit)) := by
        intro y hy
        exact ⟨hV.le hy.1, (GlobalTheory.LB.pull_U i J).le hy.2⟩
      have key := congrArg (i.appLE _ _ hle).hom (hrel j (J PUnit.unit))
      simp only [map_mul, hAR] at key
      simp only [hf, resG_appLE]
      exact key
  · intro y
    have hker : ∀ (J : (B.pull i).ι) (h : y ∈ (B.pull i).U J),
        RingHom.ker (coneHom (i ≫ p) (fun k => GlobalTheory.secPull (s k) i) y J h) =
          RingHom.ker (coneHom p s (i y) (J PUnit.unit) ((GlobalTheory.LB.pull_U i J).le h)) := by
      intro J h
      have heq : coneHom (i ≫ p) (fun k => GlobalTheory.secPull (s k) i) y J h =
          (Polynomial.mapRingHom (i.residueFieldMap y).hom).comp
            (coneHom p s (i y) (J PUnit.unit) ((GlobalTheory.LB.pull_U i J).le h)) := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp only [coneHom, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom,
            Polynomial.map_C]
          rw [algX_comp i p (GlobalTheory.LB.pull_U i J).le a]
          congr 1
          exact eval_appLE i (GlobalTheory.LB.pull_U i J).le y h _
        · intro k
          simp only [coneHom, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Polynomial.coe_mapRingHom,
            Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
          rw [hf]
          congr 2
          exact eval_appLE i (GlobalTheory.LB.pull_U i J).le y h _
      rw [heq]
      exact RingHom.ker_comp_of_injective _ (Polynomial.map_injective _ (i.residueFieldMap y).hom.injective)
    apply le_antisymm
    · refine le_iInf₂ fun j hj => ?_
      let J : (B.pull i).ι := fun _ => j
      have hJ : y ∈ (B.pull i).U J := (GlobalTheory.LB.pull_U i J).ge hj
      exact (iInf₂_le J hJ).trans_eq (hker J hJ)
    · refine le_iInf₂ fun J hJ => ?_
      rw [hker J hJ]
      exact iInf₂_le (J PUnit.unit) ((GlobalTheory.LB.pull_U i J).le hJ)
  · intro u su hc J
    rw [hf, hc (J PUnit.unit), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← algX_comp, hf]
end ChowFormHeightComparison₂.CF
