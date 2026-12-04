-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_C_exists_loc_dc4295a5dae3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:22.798706+00:00
-- url     : https://prove2.me/submissions/11ffde8a-a4d7-4a17-8a70-8fa92b346d89

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_43.hex_0a.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_EvaluationGenEqZero
import Theorems.hex_af.hex_5e.Thm_P2M_ChowFormHeightComparison__CF_C_exists_homogenise_716be12a067f
import Theorems.hex_41.hex_0e.Thm_P2M_ChowFormHeightComparison__CF_C_resG_algX_7f5d5a9da660
import Theorems.hex_59.hex_23.Thm_P2M_ChowFormHeightComparison__CF_C_evaluation_resG_7b4232c83629
import Theorems.hex_c7.hex_c1.Thm_P2M_ChowFormHeightComparison__CF_C_loc_ne_zero_iff_637d5f7c08ec
import Theorems.hex_2b.hex_01.Thm_P2M_ChowFormHeightComparison__CF_C_loc_ratio_0be5dc282a39
import Theorems.hex_14.hex_89.Thm_P2M_ChowFormHeightComparison__CF_C_mem_ptIdeal_iff_4ff36dcaae7b
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_8a.hex_ac.Thm_GlobalTheory_CxPts_ev_ofHom
import Theorems.hex_37.hex_77.Thm_GlobalTheory_CxPts_ofHom_mem
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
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
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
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
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
variable {R : Type} [CommRing R] {m : ℕ}
variable {Z : Scheme.{0}} {B : LB Z} {p : Z ⟶ Sp R} {s : Fin m → B.Sec} {σ : R →+* ℂ}
variable {y y' : CxPts p σ} {i j : B.ι}
variable [IsIntegral Z]
namespace ChowFormHeightComparison₂.CF.C
theorem _root_.solution (hE : Emb p s) {x : Fin m → ℂ} (hx : x ≠ 0)
    (h : ∀ q ∈ ptIdeal p s (genericPoint Z), eval₂ σ x q = 0) :
    ∃ (y : CxPts p σ) (c : ℂ), c ≠ 0 ∧ x = c • loc p s σ (pick hE.isLB y) y := by
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra hne
    push_neg at hne
    exact hx (funext hne)
  obtain ⟨hU, t, hsurj, ht⟩ := hE.chart k
  have hgen : genericPoint Z ∈ nonzeroLocus (s k) := by
    by_contra hg
    apply hk
    have hmem : (X k : MvPolynomial (Fin m) R) ∈ ptIdeal p s (genericPoint Z) := by
      rw [mem_ptIdeal_iff]
      intro i hi
      have h0 : Z.evaluation (B.U i) (genericPoint Z) hi ((s k).f i) = 0 := by
        rw [Scheme.evaluation_eq_zero_iff_notMem_basicOpen]
        intro hb
        exact hg (TopologicalSpace.Opens.mem_iSup.2 ⟨i, hb⟩)
      simp [coneHom, h0]
    simpa using h _ hmem
  have hker : RingHom.ker (eval₂Hom (algX p (nonzeroLocus (s k))) t) ≤
      RingHom.ker (eval₂Hom σ (fun j => x j / x k)) := by
    intro r hr
    rw [RingHom.mem_ker] at hr ⊢
    obtain ⟨N, r', hr'⟩ := exists_homogenise k r
    have hmem : r' ∈ ptIdeal p s (genericPoint Z) := by
      rw [mem_ptIdeal_iff]
      intro i hi
      have hgi : genericPoint Z ∈ nonzeroLocus (s k) ⊓ B.U i := ⟨hgen, hi⟩
      have hrel : ∀ j, Z.evaluation (B.U i) _ hi ((s j).f i) =
          Z.evaluation (nonzeroLocus (s k)) _ hgen (t j) * Z.evaluation (B.U i) _ hi ((s k).f i) := by
        intro j
        have := congrArg (Z.evaluation _ _ hgi) (ht j i)
        rw [map_mul, evaluation_resG, evaluation_resG, evaluation_resG] at this
        exact this
      have halg : ∀ a, Z.evaluation (B.U i) _ hi (algX p (B.U i) a) =
          Z.evaluation (nonzeroLocus (s k)) _ hgen (algX p _ a) := by
        intro a
        rw [← evaluation_resG inf_le_right hgi, ← evaluation_resG inf_le_left hgi, resG_algX, resG_algX]
      have key := hr' (Polynomial (Z.residueField (genericPoint Z)))
        (Polynomial.C.comp ((Z.evaluation (B.U i) _ hi).hom.comp (algX p (B.U i))))
        (fun j => Polynomial.X * Polynomial.C (Z.evaluation (B.U i) _ hi ((s j).f i)))
        (fun j => Polynomial.C (Z.evaluation (nonzeroLocus (s k)) _ hgen (t j)))
        (fun j => by rw [hrel j, map_mul]; ring)
      have hf : Polynomial.C.comp ((Z.evaluation (B.U i) _ hi).hom.comp (algX p (B.U i))) =
          (Polynomial.C.comp (Z.evaluation (nonzeroLocus (s k)) _ hgen).hom).comp (algX p _) := by
        ext a
        simp [halg]
      have hb : (fun j => Polynomial.C (Z.evaluation (nonzeroLocus (s k)) _ hgen (t j))) =
          (Polynomial.C.comp (Z.evaluation (nonzeroLocus (s k)) _ hgen).hom) ∘ t := rfl
      rw [hf, hb, ← MvPolynomial.eval₂_comp_left] at key
      simp only [coe_eval₂Hom] at hr
      rw [hr, map_zero, mul_zero] at key
      simp only [coneHom, coe_eval₂Hom]
      rw [hf]
      simpa using key
    have key := hr' ℂ σ x (fun j => x j / x k) (fun j => by field_simp)
    rw [h r' hmem] at key
    simp only [coe_eval₂Hom]
    exact (mul_eq_zero.1 key.symm).resolve_left (pow_ne_zero _ hk)
  obtain ⟨φ, hφ⟩ : ∃ φ : Γ(Z, nonzeroLocus (s k)) →+* ℂ,
      ∀ r, φ (eval₂Hom (algX p _) t r) = eval₂ σ (fun j => x j / x k) r :=
    ⟨_, fun r => RingHom.liftOfSurjective_comp_apply _ hsurj ⟨_, hker⟩ r⟩
  have hφa : ∀ a, φ (algX p _ a) = σ a := by
    intro a
    simpa using hφ (C a)
  obtain ⟨y, hy⟩ : ∃ y, y = ofHom hU φ hφa := ⟨_, rfl⟩
  have hyU : y ∈ ptsIn p σ (nonzeroLocus (s k)) := hy ▸ ofHom_mem hU φ hφa
  have hi := mem_pick hE.isLB y
  have hkne : loc p s σ (pick hE.isLB y) y k ≠ 0 := (loc_ne_zero_iff hi k).2 hyU
  have hev : ∀ l, ev p σ _ (t l) y = x l / x k := by
    intro l
    rw [hy, ev_ofHom]
    simpa using hφ (X l)
  refine ⟨y, x k / loc p s σ (pick hE.isLB y) y k, div_ne_zero hk hkne, ?_⟩
  funext l
  rw [Pi.smul_apply, smul_eq_mul, loc_ratio ht hyU hi l, hev l]
  field_simp
end ChowFormHeightComparison₂.CF.C
