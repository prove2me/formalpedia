-- Prove2me | Definitions.hex_26.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightFamilyExistsOfWeightsT2
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightFamilyExistsOfWeightsT2
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T06:41:46.230877+00:00
-- url     : https://prove2.me/theorems/2633f17d-5f23-515f-a2d3-8d69d2aa9c03
-- title:
--   Weight Family Exists Of Weights T2
-- statement:
--   Definitions and structural lemmas for Weight Family Exists Of Weights T2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightFamilyExistsOfWeightsT2.lean

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Theorems.hex_2e.hex_27.Thm_GlobalTheory_AlgChart_holo_trans
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_4e.hex_c6.Thm_GlobalTheory_ChartGlue_contDiffOn_real
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_91.hex_e2.Thm_GlobalTheory_CxPts_ev_ne_zero
import Theorems.hex_19.hex_3a.Thm_GlobalTheory_CxPts_gv_mul
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_0f.hex_f3.Thm_GlobalTheory_Points_PtsOver_locallyCompactSpace
import Theorems.hex_88.hex_7a.Thm_GlobalTheory_Points_Pts_locallyCompactSpace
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
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff Manifold
namespace GlobalTheory
open CxPts
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
namespace AnRead
variable (R : AnRead p σ D)
@[reducible] def chartedSpace : ChartedSpace (V D) (CxPts p σ) where
  atlas := range fun i => (R.chart i).e
  chartAt y := (R.chart (R.cover y).choose).e
  mem_chart_source y := (R.cover y).choose_spec
  chart_mem_atlas _ := mem_range_self _
theorem isManifold : letI := R.chartedSpace; IsManifold 𝓘(ℝ, V D) ∞ (CxPts p σ) := by
  let := R.chartedSpace
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  have ho := isOpen_over (R.chart i).e (R.chart j).e.open_source
  have ht : ContDiffOn ℝ ∞ ((R.chart j).e ∘ (R.chart i).e.symm) _ := (contDiffOn_piLp 2).2 fun a =>
    contDiffOn_real ho (differentiableOn_euclidean.1 ((R.chart i).holo_trans _) a)
  simpa using ht
variable {R}
theorem smoothOn_iff_contMDiffOn {S : Set (CxPts p σ)} (hS : IsOpen S) {f : CxPts p σ → ℝ} :
    letI := R.chartedSpace; R.SmoothOn S f ↔ ContMDiffOn 𝓘(ℝ, V D) 𝓘(ℝ) ∞ f S := by
  let := R.chartedSpace
  have := R.isManifold
  constructor
  · intro h
    rw [contMDiffOn_iff]
    refine ⟨h.continuousOn hS, fun x w => ?_⟩
    simp only [mfld_simps, chartAt_self_eq]
    exact h (R.cover x).choose
  · intro h i
    have hi : (R.chart i).e ∈ IsManifold.maximalAtlas 𝓘(ℝ, V D) ∞ (CxPts p σ) :=
      IsManifold.subset_maximalAtlas (mem_range_self i)
    exact contMDiffOn_iff_contDiffOn.1 (h.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hi).mono inter_subset_left) fun _ hv => hv.2)
end AnRead
namespace Weight
theorem exists_smooth_weight_of_t2 [T2Space (CxPts p σ)] [SecondCountableTopology (CxPts p σ)]
    (R : AnRead p σ D) (B : LB Y) (hB : B.IsLB) : ∃ φ : Weight p σ B, φ.IsSmooth R := by
  let := R.chartedSpace
  have := R.isManifold
  have : LocallyCompactSpace (CxPts p σ) := ChartedSpace.locallyCompactSpace (V D) _
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V D) isClosed_univ
    (fun i => ptsIn p σ (B.U i)) (fun _ => isOpen_ptsIn _)
    fun y _ => mem_iUnion.2 ⟨_, mem_pick hB y⟩
  refine ⟨⟨hB, fun i y => ∑ᶠ l, χ l y • Real.log (‖gv p σ B i l y‖ ^ 2), fun i j y hi hj => ?_⟩,
    fun i => ?_⟩
  · rw [← χ.sum_finsupport_smul_eq_finsum y fun l y => Real.log (‖gv p σ B j l y‖ ^ 2),
      ← χ.sum_finsupport_smul_eq_finsum y fun l y => Real.log (‖gv p σ B i l y‖ ^ 2),
      ← one_smul ℝ (Real.log (‖gv p σ B i j y‖ ^ 2)), ← χ.sum_finsupport y (mem_univ y),
      Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : y ∈ ptsIn p σ (B.U l) := hχ l (subset_tsupport _ ((χ.mem_finsupport y).1 hl))
    rw [← gv_mul hB hi hj hl', log_normSq_mul (gv_ne_zero hi hj) (gv_ne_zero hj hl'), ← smul_sub,
      add_sub_cancel_left]
  · refine (AnRead.smoothOn_iff_contMDiffOn (isOpen_ptsIn _)).2 fun y hy => ?_
    refine (χ.contMDiffAt_finsum (n := (⊤ : ℕ∞))
      (g := fun l y => Real.log (‖gv p σ B i l y‖ ^ 2)) fun l hl => ?_).contMDiffWithinAt
    have ho := isOpen_ptsIn (p := p) (σ := σ) (B.U i ⊓ B.U l)
    exact ((AnRead.smoothOn_iff_contMDiffOn ho).1 ((R.holoOn_ev _ (B.g i l).val).smoothOn_log ho
      fun _ hz => ev_ne_zero hz (B.g i l).isUnit)).contMDiffAt
      (ho.mem_nhds (mem_ptsIn_inf.2 ⟨hy, hχ l hl⟩))
end Weight
namespace WeightFamily
variable [SmoothOfRelativeDimension D p] {κ : Type}
def ofWeights [T2Space (CxPts p σ)] [SecondCountableTopology (CxPts p σ)] (R : AnRead p σ D)
    (K : CanonLB p D) (L : κ → LB Y) (φ : ∀ a, Weight p σ (L a)) (h : ∀ a, (φ a).IsSmooth R) :
    WeightFamily R κ where
  K := K
  φK := (Weight.exists_smooth_weight_of_t2 R K.bundle K.isLB).choose
  smoothK := (Weight.exists_smooth_weight_of_t2 R K.bundle K.isLB).choose_spec
  L := L
  φ := φ
  smooth := h
end WeightFamily
end GlobalTheory


