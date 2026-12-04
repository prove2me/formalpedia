-- Prove2me | Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:17:36.079475+00:00
-- url     : https://prove2.me/theorems/82284f64-f4fa-5641-9ba4-8b350e60776f
-- title:
--   Second Countable Topology Of Is Proj Over
-- statement:
--   Definitions and structural lemmas for Second Countable Topology Of Is Proj Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SecondCountableTopologyOfIsProjOver.lean

import Mathlib
import Definitions.hex_83.hex_ba.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_LintegralBallRpowLtTop
import Definitions.hex_67.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_APrimeI
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NoCommonZeroCombVal
import Definitions.hex_13.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOnEqZeroOfEqOne
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_1a.hex_53.Thm_GlobalTheory_AbLaw_SecOnR_ext_of_cover
import Theorems.hex_e2.hex_4e.Thm_GlobalTheory_AbLaw_SecOn_ext_of_cover
import Theorems.hex_71.hex_f3.Thm_GlobalTheory_Adelic_smoothOfRelativeDimension_pspace
import Theorems.hex_02.hex_f7.Thm_GlobalTheory_AlgChart_exists_mem_source
import Theorems.hex_9b.hex_52.Thm_GlobalTheory_AlgChart_exists_of_etale
import Theorems.hex_2e.hex_27.Thm_GlobalTheory_AlgChart_holo_trans
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_99.hex_91.Thm_GlobalTheory_CanonLB_isLB_adj
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_23.hex_6f.Thm_GlobalTheory_ChartGlue_contDiffOn_log_normSq
import Theorems.hex_4e.hex_c6.Thm_GlobalTheory_ChartGlue_contDiffOn_real
import Theorems.hex_70.hex_37.Thm_GlobalTheory_ChartGlue_ext_of_cover
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_91.hex_e2.Thm_GlobalTheory_CxPts_ev_ne_zero
import Theorems.hex_d5.hex_40.Thm_GlobalTheory_CxPts_gv_canon
import Theorems.hex_19.hex_3a.Thm_GlobalTheory_CxPts_gv_mul
import Theorems.hex_0f.hex_1e.Thm_GlobalTheory_CxPts_gv_pow
import Theorems.hex_11.hex_ea.Thm_GlobalTheory_CxPts_gv_self
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_b3.hex_8d.Thm_GlobalTheory_CxPts_mem_pow_iff
import Theorems.hex_23.hex_13.Thm_GlobalTheory_CxPts_rv_chart
import Theorems.hex_9c.hex_af.Thm_GlobalTheory_CxPts_rv_mul
import Theorems.hex_50.hex_15.Thm_GlobalTheory_CxPts_rv_ne_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_77.hex_d2.Thm_GlobalTheory_ProjSpace_iSup_nonzeroLocus_coord
import Theorems.hex_46.hex_54.Thm_GlobalTheory_ProjSpace_isUnit_jacSec_coord
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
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
import Theorems.hex_7f.hex_c9.Thm_GlobalTheory_Weight_sum_nsq_fs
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
import Theorems.hex_35.hex_99.Thm_GlobalTheory_log_normSq_zpow
import Theorems.hex_68.hex_aa.Thm_GlobalTheory_normSq_mul_exp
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
import Theorems.hex_2f.hex_ae.Thm_P2M_GlobalTheory_Weight_ofPairs___72688fd7f035
import Theorems.hex_35.hex_3d.Thm_P2M_GlobalTheory_Weight_zpow___49dc4175e59e
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_7b.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_triv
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
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff TensorProduct
open MeasureTheory ReciprocityTheory.L2DbarEstimates.Y
open scoped ENNReal
namespace GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open CxPts
structure AnRead (p : Y ⟶ Sp k) (σ : k →+* ℂ) (D : ℕ) where

  ι : Type

  chart : ι → AlgChart p σ D

  cover : ∀ y, ∃ i, y ∈ (chart i).e.source
namespace AnRead
variable {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
variable (p σ D) in

def all [SmoothOfRelativeDimension D p] : AnRead p σ D := ⟨_, id, AlgChart.exists_mem_source⟩
instance nonempty [SmoothOfRelativeDimension D p] : Nonempty (AnRead p σ D) := ⟨all p σ D⟩
variable (R R' : AnRead p σ D) {S T : Set (CxPts p σ)}
def HoloOn (S : Set (CxPts p σ)) (f : CxPts p σ → ℂ) : Prop :=
  ∀ i, DifferentiableOn ℂ (f ∘ (R.chart i).e.symm)
    ((R.chart i).e.target ∩ (R.chart i).e.symm ⁻¹' S)
def SmoothOn (S : Set (CxPts p σ)) (f : CxPts p σ → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (f ∘ (R.chart i).e.symm) ((R.chart i).e.target ∩ (R.chart i).e.symm ⁻¹' S)
theorem holoOn_ev (W : Y.Opens) (f : Γ(Y, W)) : R.HoloOn (ptsIn p σ W) (ev p σ W f) :=
  fun i => (R.chart i).holo W f
variable {R}
theorem exists_eventuallyEq (c : AlgChart p σ D) {v : V D} (hv : v ∈ c.e.target) {E : Type*}
    (f : CxPts p σ → E) : ∃ i, c.e.symm v ∈ (R.chart i).e.source ∧
      f ∘ c.e.symm =ᶠ[𝓝 v] (f ∘ (R.chart i).e.symm) ∘ (R.chart i).e ∘ c.e.symm := by
  obtain ⟨i, hi⟩ := R.cover (c.e.symm v)
  exact ⟨i, hi, eventually_of_mem ((isOpen_over c.e (R.chart i).e.open_source).mem_nhds ⟨hv, hi⟩)
    fun w hw => (congrArg f ((R.chart i).e.left_inv hw.2)).symm⟩
theorem HoloOn.chart {f : CxPts p σ → ℂ} (h : R.HoloOn S f) (hS : IsOpen S) (c : AlgChart p σ D) :
    DifferentiableOn ℂ (f ∘ c.e.symm) (c.e.target ∩ c.e.symm ⁻¹' S) := fun v hv => by
  obtain ⟨i, hi, e⟩ := exists_eventuallyEq (R := R) c hv.1 f
  exact ((((h i).differentiableAt ((isOpen_over _ hS).mem_nhds (mem_over _ hi hv.2))).comp v
    ((c.holo_trans _).differentiableAt ((isOpen_over _ (R.chart i).e.open_source).mem_nhds
      ⟨hv.1, hi⟩))).congr_of_eventuallyEq e).differentiableWithinAt
theorem SmoothOn.chart {f : CxPts p σ → ℝ} (h : R.SmoothOn S f) (hS : IsOpen S)
    (c : AlgChart p σ D) : ContDiffOn ℝ ∞ (f ∘ c.e.symm) (c.e.target ∩ c.e.symm ⁻¹' S) :=
  fun v hv => by
  obtain ⟨i, hi, e⟩ := exists_eventuallyEq (R := R) c hv.1 f
  have ho := isOpen_over c.e (R.chart i).e.open_source
  have ht : ContDiffOn ℝ ∞ ((R.chart i).e ∘ c.e.symm) _ := (contDiffOn_piLp 2).2 fun a =>
    contDiffOn_real ho (differentiableOn_euclidean.1 (c.holo_trans _) a)
  exact ((((h i).contDiffAt ((isOpen_over _ hS).mem_nhds (mem_over _ hi hv.2))).comp v
    (ht.contDiffAt (ho.mem_nhds ⟨hv.1, hi⟩))).congr_of_eventuallyEq e).contDiffWithinAt
theorem HoloOn.mono {f : CxPts p σ → ℂ} (h : R.HoloOn S f) (e : T ⊆ S) : R.HoloOn T f :=
  fun i => (h i).mono fun _ hv => ⟨hv.1, e hv.2⟩
theorem SmoothOn.mono {f : CxPts p σ → ℝ} (h : R.SmoothOn S f) (e : T ⊆ S) : R.SmoothOn T f :=
  fun i => (h i).mono fun _ hv => ⟨hv.1, e hv.2⟩
theorem HoloOn.congr {f g : CxPts p σ → ℂ} (h : R.HoloOn S f) (e : ∀ y ∈ S, g y = f y) :
    R.HoloOn S g := fun i => (h i).congr fun _ hv => e _ hv.2
theorem SmoothOn.congr {f g : CxPts p σ → ℝ} (h : R.SmoothOn S f) (e : ∀ y ∈ S, g y = f y) :
    R.SmoothOn S g := fun i => (h i).congr fun _ hv => e _ hv.2
theorem continuousOn_of_charts {E : Type*} [TopologicalSpace E] {f : CxPts p σ → E} (hS : IsOpen S)
    (h : ∀ i, ContinuousOn (f ∘ (R.chart i).e.symm)
      ((R.chart i).e.target ∩ (R.chart i).e.symm ⁻¹' S)) : ContinuousOn f S := fun y hy => by
  obtain ⟨i, hi⟩ := R.cover y
  refine ((((h i).continuousAt ((isOpen_over _ hS).mem_nhds (mem_over _ hi hy))).comp
    ((R.chart i).e.continuousAt hi)).congr ?_).continuousWithinAt
  exact eventually_of_mem ((R.chart i).e.open_source.mem_nhds hi) fun z hz =>
    congrArg f ((R.chart i).e.left_inv hz)
theorem HoloOn.continuousOn {f : CxPts p σ → ℂ} (h : R.HoloOn S f) (hS : IsOpen S) :
    ContinuousOn f S := continuousOn_of_charts hS fun i => (h i).continuousOn
theorem SmoothOn.continuousOn {f : CxPts p σ → ℝ} (h : R.SmoothOn S f) (hS : IsOpen S) :
    ContinuousOn f S := continuousOn_of_charts hS fun i => (h i).continuousOn
theorem HoloOn.smoothOn_log {f : CxPts p σ → ℂ} (h : R.HoloOn S f) (hS : IsOpen S)
    (h0 : ∀ y ∈ S, f y ≠ 0) : R.SmoothOn S fun y => Real.log (‖f y‖ ^ 2) :=
  fun i => contDiffOn_log_normSq (isOpen_over _ hS) (h i) fun _ hv => h0 _ hv.2
end AnRead
variable {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
namespace AnRead
variable {R : AnRead p σ D} {A B : LB Y} {S : Set (CxPts p σ)}
theorem holoOn_of_cover {ι : Type*} {T : ι → Set (CxPts p σ)} (hT : ∀ j, IsOpen (T j))
    (hc : ∀ y ∈ S, ∃ j, y ∈ T j) {f : CxPts p σ → ℂ} (h : ∀ j, R.HoloOn (S ∩ T j) f) :
    R.HoloOn S f := fun i => differentiableOn_of_locally_differentiableOn fun _ hv => by
  obtain ⟨j, hj⟩ := hc _ hv.2
  exact ⟨_, isOpen_over (R.chart i).e (hT j), ⟨hv.1, hj⟩,
    (h j i).mono fun _ hw => ⟨hw.1.1, hw.1.2, hw.2.2⟩⟩
theorem smoothOn_of_cover {ι : Type*} {T : ι → Set (CxPts p σ)} (hT : ∀ j, IsOpen (T j))
    (hc : ∀ y ∈ S, ∃ j, y ∈ T j) {f : CxPts p σ → ℝ} (h : ∀ j, R.SmoothOn (S ∩ T j) f) :
    R.SmoothOn S f := fun i => contDiffOn_of_locally_contDiffOn fun _ hv => by
  obtain ⟨j, hj⟩ := hc _ hv.2
  exact ⟨_, isOpen_over (R.chart i).e (hT j), ⟨hv.1, hj⟩,
    (h j i).mono fun _ hw => ⟨hw.1.1, hw.1.2, hw.2.2⟩⟩
theorem holoOn_ev_of_subset {W : Y.Opens} (f : Γ(Y, W)) (h : S ⊆ ptsIn p σ W) :
    R.HoloOn S (ev p σ W f) := (R.holoOn_ev W f).mono h
theorem HoloOn.mul {f g : CxPts p σ → ℂ} (hf : R.HoloOn S f) (hg : R.HoloOn S g) :
    R.HoloOn S fun y => f y * g y := fun i => (hf i).mul (hg i)
theorem HoloOn.zpow {f : CxPts p σ → ℂ} (hf : R.HoloOn S f) (h0 : ∀ y ∈ S, f y ≠ 0) (n : ℤ) :
    R.HoloOn S fun y => f y ^ n := fun i => (hf i).zpow (Or.inl fun _ hv => h0 _ hv.2)
theorem HoloOn.inv {f : CxPts p σ → ℂ} (hf : R.HoloOn S f) (h0 : ∀ y ∈ S, f y ≠ 0) :
    R.HoloOn S fun y => (f y)⁻¹ := fun i => (hf i).inv fun _ hv => h0 _ hv.2
variable (R B) in

def holSec : Submodule ℂ (B.ι → CxPts p σ → ℂ) where
  carrier := {s | s ∈ fibSec p σ B ∧ ∀ i, R.HoloOn (ptsIn p σ (B.U i)) (s i)}
  zero_mem' := ⟨zero_mem _, fun _ _ => differentiableOn_const (0 : ℂ)⟩
  add_mem' hs ht := ⟨add_mem hs.1 ht.1, fun i j => (hs.2 i j).add (ht.2 i j)⟩
  smul_mem' c _ hs := ⟨Submodule.smul_mem _ c hs.1, fun i j => (hs.2 i j).const_smul c⟩
variable (R) in

theorem secVal_mem_holSec (s : B.Sec) : secVal p σ s ∈ R.holSec B :=
  ⟨secVal_mem s, fun _ => R.holoOn_ev _ _⟩
variable (R B) in

def valC : SecC p σ B →ₗ[ℂ] R.holSec B :=
  SecC.val.codRestrict _ (SecC.val_mem_of R.secVal_mem_holSec)
@[simp] theorem coe_valC (x : SecC p σ B) : (R.valC B x : B.ι → CxPts p σ → ℂ) = SecC.val x := rfl
end AnRead
namespace Weight
open AnRead
variable {R : AnRead p σ D} {A B : LB Y} {φ : Weight p σ B}
def IsSmooth (φ : Weight p σ B) (R : AnRead p σ D) : Prop :=
  ∀ i, R.SmoothOn (ptsIn p σ (B.U i)) (φ.φ i)
def SemiPos (φ : Weight p σ B) (R : AnRead p σ D) : Prop :=
  ∀ (i : B.ι) (c : R.ι), ∀ y ∈ (R.chart c).e.source ∩ ptsIn p σ (B.U i), ∀ ξ : Fin D → ℂ,
    0 ≤ (ReciprocityTheory.L2DbarEstimates.leviV D (fun v => (φ.φ i ((R.chart c).e.symm v) : ℂ)) ((R.chart c).e y) ξ).re
def StrictPos (φ : Weight p σ B) (R : AnRead p σ D) : Prop :=
  ∀ (i : B.ι) (c : R.ι), ∀ y ∈ (R.chart c).e.source ∩ ptsIn p σ (B.U i), ∀ ξ : Fin D → ℂ, ξ ≠ 0 →
    0 < (ReciprocityTheory.L2DbarEstimates.leviV D (fun v => (φ.φ i ((R.chart c).e.symm v) : ℂ)) ((R.chart c).e y) ξ).re
theorem IsSmooth.tens {ψ : Weight p σ A} (h' : ψ.IsSmooth R) (h : φ.IsSmooth R) :
    (ψ.tens φ).IsSmooth R := fun i c =>
  ((h' i.1).mono (ptsIn_mono inf_le_left) c).add ((h i.2).mono (ptsIn_mono inf_le_right) c)
theorem IsSmooth.zpow (h : φ.IsSmooth R) (n : ℤ) : (φ.zpow n).IsSmooth R := fun j =>
  SmoothOn.congr (f := fun y => n * φ.φ (j PUnit.unit) y)
    (fun c => contDiffOn_const.mul ((h _).mono (fun _ => mem_pow_iff.1) c))
    fun y _ => φ.zpow_φ n j y
theorem isSmooth_ofPairs {hA : A.IsLB} {hB : B.IsLB} {ψ : A.ι → B.ι → CxPts p σ → ℝ} {h}
    (hψ : ∀ a b, R.SmoothOn (ptsIn p σ (A.U a) ∩ ptsIn p σ (B.U b)) (ψ a b)) :
    (ofPairs hA hB ψ h).IsSmooth R := fun a =>
  smoothOn_of_cover (fun b => isOpen_ptsIn (B.U b)) (fun y _ => ⟨_, mem_pick hB y⟩)
    fun b => (hψ a b).congr fun _ hy => ofPairs_φ hy.1 hy.2
theorem IsSmooth.cancel (hA : A.IsLB) {χ : Weight p σ (CechPic.tens A B)} (h' : χ.IsSmooth R)
    (h : φ.IsSmooth R) : (cancel hA χ φ).IsSmooth R :=
  isSmooth_ofPairs fun a b c => ((h' (a, b)).mono (fun _ => mem_ptsIn_inf.2) c).sub
    ((h b).mono inter_subset_right c)
theorem IsSmooth.ofIso (h : φ.IsSmooth R) (hA : A.IsLB) (w : LB.Iso B A) (hw : w.IsGen) :
    (φ.ofIso hA w hw).IsSmooth R :=
  isSmooth_ofPairs fun a b c => ((h b).mono inter_subset_right c).add
    ((holoOn_ev_of_subset (w.s (a, b)).val fun _ => mem_ptsIn_inf.2).smoothOn_log
      ((isOpen_ptsIn _).inter (isOpen_ptsIn _)) (fun _ hy => ev_iso_ne_zero w hy.2 hy.1) c)
theorem isSmooth_fs {α : Type*} [Fintype α] {e : α → B.ι → CxPts p σ → ℂ} (hB : B.IsLB)
    (he : ∀ a, e a ∈ R.holSec B) (h : NoCommonZero e) :
    (fs hB e (fun a => (he a).1) h).IsSmooth R := fun i c =>
  (ContDiffOn.sum (f := fun a v => ‖e a i ((R.chart c).e.symm v)‖ ^ 2) fun a _ =>
    (contDiffOn_real (isOpen_over _ (isOpen_ptsIn _)) ((he a).2 i c)).norm_sq ℂ).log
    fun _ hv => (h.sum_pos hv.2).ne'
theorem isSmooth_fsBasis {α : Type*} [Fintype α] [DecidableEq α] (hB : B.IsLB) (b : α → B.Sec)
    (hb : ⨆ j, nonzeroLocus (b j) = ⊤) (M : Matrix α α ℂ) (hM : M.det ≠ 0) :
    (fsBasis p σ hB b hb M hM).IsSmooth R :=
  isSmooth_fs hB (fun a => combVal_eq (p := p) (σ := σ) b M a ▸ (R.valC B _).2) _
def ofFun (u : CxPts p σ → ℝ) : Weight p σ (LB.triv Y) where
  isLB := LB.isLB_triv Y
  φ _ := u
  trans _ _ _ hi _ := by
    rw [gv_self (LB.isLB_triv Y) hi, norm_one, one_pow, Real.log_one, sub_zero]
end Weight
section Integral
variable [SmoothOfRelativeDimension D p] {B : LB Y} (K : CanonLB p D) (φ : Weight p σ B)
  (f : (tens K.bundle B).ι → CxPts p σ → ℂ)
namespace AlgChart
variable (c c' : AlgChart p σ D) {y : CxPts p σ}
def topCoeff (a : K.bundle.ι) (b : B.ι) (y : CxPts p σ) : ℂ :=
  rv σ c.isFrame (K.isFrame a) y * f (a, b) y
def topDens (y : CxPts p σ) : ℝ :=
  2 ^ D * (‖c.topCoeff K f (pick K.isLB y) (pick φ.isLB y) y‖ ^ 2 *
    Real.exp (-φ.φ (pick φ.isLB y) y))
variable {f} in

theorem topDens_eq (hf : f ∈ fibSec p σ (tens K.bundle B)) (hy : y ∈ c.e.source) {a : K.bundle.ι}
    {b : B.ι} (ha : y ∈ ptsIn p σ (K.bundle.U a)) (hb : y ∈ ptsIn p σ (B.U b)) :
    c.topDens K φ f y = 2 ^ D * (‖c.topCoeff K f a b y‖ ^ 2 * Real.exp (-φ.φ b y)) := by
  have ha' := mem_pick K.isLB y
  have hb' := mem_pick φ.isLB y
  have e : y ∈ ptsIn p σ ((tens K.bundle B).U (a, b)) := mem_ptsIn_inf.2 ⟨ha, hb⟩
  have e' : y ∈ ptsIn p σ ((tens K.bundle B).U (pick K.isLB y, pick φ.isLB y)) :=
    mem_ptsIn_inf.2 ⟨ha', hb'⟩
  rw [topDens, ← normSq_mul_exp (gv_ne_zero hb hb'), φ.trans b _ y hb hb', sub_add_cancel, topCoeff,
    topCoeff, hf.1 _ _ y e e', gv_tens e e', gv_canon,
    ← rv_mul _ (K.isFrame a) _ (c.source_subset hy) ha ha']
  congr 4
  ring
theorem topDens_trans (hy : y ∈ c.e.source) (hy' : y ∈ c'.e.source) :
    c.topDens K φ f y = ‖transDet c.e c'.e y‖ ^ 2 * c'.topDens K φ f y := by
  rw [topDens, topDens, topCoeff, topCoeff, ← rv_mul _ c'.isFrame _ (c.source_subset hy)
    (c'.source_subset hy') (mem_pick K.isLB y), rv_chart c c' hy hy', mul_assoc (transDet _ _ _),
    norm_mul]
  ring
theorem chartMeas_topDens {A : Set (CxPts p σ)} (hA : MeasurableSet A) (h : A ⊆ c.e.source)
    (h' : A ⊆ c'.e.source) : chartMeas c.e (fun y => ENNReal.ofReal (c.topDens K φ f y)) A =
      chartMeas c'.e (fun y => ENNReal.ofReal (c'.topDens K φ f y)) A :=
  chartMeas_eq _ _ (c.holo_trans c') hA h h' fun y hy => by
    rw [c.topDens_trans K φ f c' (h hy) (h' hy), ENNReal.ofReal_mul (sq_nonneg _)]
end AlgChart
namespace AnRead
variable (R : AnRead p σ D)
def topMeasure : Measure (CxPts p σ) :=
  glueMeas (fun i => (R.chart i).e) fun i y => ENNReal.ofReal ((R.chart i).topDens K φ f y)
def topInt : ℝ≥0∞ := R.topMeasure K φ f univ
variable [SecondCountableTopology (CxPts p σ)]
theorem topMeasure_apply (c : AlgChart p σ D) {A : Set (CxPts p σ)} (hA : MeasurableSet A)
    (h : A ⊆ c.e.source) : R.topMeasure K φ f A =
      ∫⁻ v in c.e '' A, ENNReal.ofReal (c.topDens K φ f (c.e.symm v)) := by
  have key : (R.topMeasure K φ f).restrict A =
      (chartMeas c.e fun y => ENNReal.ofReal (c.topDens K φ f y)).restrict A :=
    ext_of_cover _ (fun i => (R.chart i).e.open_source) R.cover fun i T hT hi => by
      rw [Measure.restrict_apply hT, Measure.restrict_apply hT, topMeasure,
        glueMeas_apply _ _ (fun i j => (R.chart i).holo_trans (R.chart j)) (fun i j y hi hj => by
          rw [(R.chart i).topDens_trans K φ f _ hi hj, ENNReal.ofReal_mul (sq_nonneg _)])
        i (hT.inter hA) (inter_subset_left.trans hi)]
      exact AlgChart.chartMeas_topDens K φ f _ c (hT.inter hA) (inter_subset_left.trans hi)
        (inter_subset_right.trans h)
  rw [← chartMeas_apply_of_subset c.e (fun y => ENNReal.ofReal (c.topDens K φ f y)) hA h,
    ← Measure.restrict_apply_self, key, Measure.restrict_apply_self]
variable {R φ f} in

theorem isLocallyFiniteMeasure_topMeasure (hφ : φ.IsSmooth R) (hf : f ∈ R.holSec (tens K.bundle B)) :
    IsLocallyFiniteMeasure (R.topMeasure K φ f) := ⟨fun y => by
  obtain ⟨i, hi⟩ := R.cover y
  set c := R.chart i
  have ha := mem_pick K.isLB y
  have hb := mem_pick φ.isLB y
  let S := ptsIn p σ (c.U ⊓ K.bundle.U (pick K.isLB y)) ∩ ptsIn p σ (B.U (pick φ.isLB y))
  have hS : IsOpen S := (isOpen_ptsIn _).inter (isOpen_ptsIn _)
  have hc : ContinuousOn (fun v => c.topDens K φ f (c.e.symm v)) (c.e.target ∩ c.e.symm ⁻¹' S) := by
    have h₁ := (holoOn_ev_of_subset (R := R) (c.isFrame.ratio (K.isFrame (pick K.isLB y))).val
      (inter_subset_left (t := ptsIn p σ (B.U (pick φ.isLB y))))).mul
      ((hf.2 (pick K.isLB y, pick φ.isLB y)).mono
        fun _ hz => mem_ptsIn_inf.2 ⟨(mem_ptsIn_inf.1 hz.1).2, hz.2⟩) i
    have h₂ := (hφ (pick φ.isLB y)).mono (inter_subset_right : S ⊆ _) i
    exact (continuousOn_const.mul ((h₁.continuousOn.norm.pow 2).mul h₂.continuousOn.neg.rexp)).congr
      fun v hv => c.topDens_eq K φ hf.1 (c.e.map_target hv.1) (mem_ptsIn_inf.1 hv.2.1).2 hv.2.2
  obtain ⟨C, hC, hCs, hCc⟩ := local_compact_nhds ((isOpen_over c.e hS).mem_nhds
    (mem_over c.e hi ⟨mem_ptsIn_inf.2 ⟨c.source_subset hi, ha⟩, hb⟩))
  have ho := c.e.isOpen_inter_preimage (isOpen_interior (s := C))
  refine ⟨_, ho.mem_nhds ⟨hi, mem_interior_iff_mem_nhds.2 hC⟩, ?_⟩
  rw [R.topMeasure_apply K φ f c ho.measurableSet inter_subset_left]
  refine (lintegral_mono_set ?_).trans_lt
    (Integrable.lintegral_lt_top ((hc.mono hCs).integrableOn_compact hCc))
  rintro _ ⟨z, hz, rfl⟩
  exact interior_subset hz.2⟩
variable {R φ f} in

theorem topInt_lt_top [CompactSpace (CxPts p σ)] (hφ : φ.IsSmooth R)
    (hf : f ∈ R.holSec (tens K.bundle B)) : R.topInt K φ f < ⊤ :=
  have := isLocallyFiniteMeasure_topMeasure K hφ hf
  isCompact_univ.measure_lt_top
end AnRead
end Integral
structure WeightFamily [SmoothOfRelativeDimension D p] (R : AnRead p σ D) (κ : Type) where

  K : CanonLB p D

  φK : Weight p σ K.bundle

  smoothK : φK.IsSmooth R

  L : κ → LB Y

  φ : ∀ a, Weight p σ (L a)

  smooth : ∀ a, (φ a).IsSmooth R
namespace WeightFamily
open AnRead
variable [SmoothOfRelativeDimension D p] {R : AnRead p σ D} {κ : Type} (F : WeightFamily R κ)
abbrev Idx : Type := R.ι × F.K.bundle.ι × ∀ a, (F.L a).ι
def dom (c : F.Idx) : Set (CxPts p σ) :=
  ptsIn p σ (F.K.bundle.U c.2.1) ∩ ⋂ a, ptsIn p σ ((F.L a).U (c.2.2 a))
variable [Fintype κ]
def refine : AnRead p σ D where
  ι := F.Idx
  chart c := (R.chart c.1).restr (F.dom c)
    ((isOpen_ptsIn _).inter (isOpen_iInter_of_finite fun _ => isOpen_ptsIn _))
  cover y := by
    obtain ⟨i, hi⟩ := R.cover y
    exact ⟨(i, pick F.K.isLB y, fun a => pick (F.φ a).isLB y), hi, mem_pick F.K.isLB y,
      mem_iInter.2 fun a => mem_pick (F.φ a).isLB y⟩
variable {F} {c c' : F.Idx} {y : CxPts p σ}
theorem mem_U (h : y ∈ (F.refine.chart c).e.source) : y ∈ ptsIn p σ (R.chart c.1).U :=
  (R.chart c.1).source_subset h.1
theorem mem_K (h : y ∈ (F.refine.chart c).e.source) : y ∈ ptsIn p σ (F.K.bundle.U c.2.1) := h.2.1
theorem mem_L (h : y ∈ (F.refine.chart c).e.source) (a : κ) :
    y ∈ ptsIn p σ ((F.L a).U (c.2.2 a)) := mem_iInter.1 h.2.2 a
variable (F)
def g₀ : Option κ → F.Idx → F.Idx → CxPts p σ → ℂ
  | none, c, c' => rv σ (R.chart c.1).isFrame (R.chart c'.1).isFrame
  | some a, c, c' => gv p σ (F.L a) (c.2.2 a) (c'.2.2 a)
def ph₀ : Option κ → F.Idx → CxPts p σ → ℝ
  | none, c => fun y =>
      F.φK.φ c.2.1 y + Real.log (‖rv σ (R.chart c.1).isFrame (F.K.isFrame c.2.1) y‖ ^ 2)
  | some a, c => (F.φ a).φ (c.2.2 a)
variable [DecidableEq κ] [T2Space (CxPts p σ)] [SecondCountableTopology (CxPts p σ)]
def atlas : WeightedAtlas D (CxPts p σ) F.Idx (Option κ → ℤ) :=
  freeAtlas (fun c => (F.refine.chart c).e) F.refine.cover
    (fun c c' => (F.refine.chart c).holo_trans (F.refine.chart c')) F.g₀
    (by
      rintro (_ | a) c c'
      · exact ((F.refine.chart c).holo _ _).mono fun v hv =>
          mem_ptsIn_inf.2 ⟨mem_U ((F.refine.chart c).e.map_target hv.1), mem_U hv.2⟩ |> And.intro hv.1
      · exact ((F.refine.chart c).holo _ _).mono fun v hv => mem_ptsIn_inf.2
          ⟨mem_L ((F.refine.chart c).e.map_target hv.1) a, mem_L hv.2 a⟩ |> And.intro hv.1)
    (by
      rintro (_ | a) c c' y h h'
      · exact rv_ne_zero _ _ (mem_U h) (mem_U h')
      · exact gv_ne_zero (mem_L h a) (mem_L h' a))
    (by
      rintro (_ | a) c c' c'' y h h' h''
      · exact (rv_mul _ _ _ (mem_U h) (mem_U h') (mem_U h'')).symm
      · exact (gv_mul (F.φ a).isLB (mem_L h a) (mem_L h' a) (mem_L h'' a)).symm)
    F.ph₀
    (by
      rintro (_ | a) c
      · refine ContDiffOn.add (((F.smoothK c.2.1) c.1).mono fun v hv =>
          ⟨hv.1, mem_K ((F.refine.chart c).e.map_target hv)⟩) ?_
        have hm (v) (hv : v ∈ (F.refine.chart c).e.target) := (F.refine.chart c).e.map_target hv
        exact contDiffOn_log_normSq (F.refine.chart c).e.open_target
          (((F.refine.chart c).holo _ _).mono fun v hv =>
            ⟨hv, mem_ptsIn_inf.2 ⟨mem_U (hm v hv), mem_K (hm v hv)⟩⟩)
          fun v hv => rv_ne_zero _ _ (mem_U (hm v hv)) (mem_K (hm v hv))
      · exact ((F.smooth a _) c.1).mono fun v hv =>
          ⟨hv.1, mem_L ((F.refine.chart c).e.map_target hv) a⟩)
    (by
      rintro (_ | a) c c' y h h'
      · have e₁ := rv_mul (R.chart c.1).isFrame (R.chart c'.1).isFrame (F.K.isFrame c'.2.1)
          (mem_U h) (mem_U h') (mem_K h')
        have e₂ := rv_mul (R.chart c.1).isFrame (F.K.isFrame c.2.1) (F.K.isFrame c'.2.1)
          (mem_U h) (mem_K h) (mem_K h')
        have e := (log_normSq_mul (rv_ne_zero _ _ (mem_U h) (mem_U h'))
          (rv_ne_zero _ _ (mem_U h') (mem_K h'))).symm.trans
          ((congrArg (fun z => Real.log (‖z‖ ^ 2)) (e₁.trans e₂.symm)).trans (log_normSq_mul
            (rv_ne_zero _ _ (mem_U h) (mem_K h)) (rv_ne_zero _ _ (mem_K h) (mem_K h'))))
        simp only [ph₀, g₀]
        rw [F.φK.trans _ _ y (mem_K h) (mem_K h'), gv_canon]
        linarith
      · exact (F.φ a).trans _ _ y (mem_L h a) (mem_L h' a))
    none fun c c' y h h' => rv_chart (F.refine.chart c) (F.refine.chart c') h h'
abbrev wt (a : κ) : Option κ → ℤ := Pi.single (some a) 1
theorem atlas_kap : F.atlas.kap = Pi.single none 1 := rfl
theorem atlas_g (m : Option κ → ℤ) (c c' : F.Idx) (y : CxPts p σ) :
    F.atlas.g m c c' y = ∏ o, F.g₀ o c c' y ^ m o := rfl
theorem atlas_ph (m : Option κ → ℤ) (c : F.Idx) (y : CxPts p σ) :
    F.atlas.ph m c y = ∑ o, m o * F.ph₀ o c y := rfl
theorem atlas_g_single (o : Option κ) (c c' : F.Idx) (y : CxPts p σ) :
    F.atlas.g (Pi.single o 1) c c' y = F.g₀ o c c' y := by
  rw [atlas_g, Fintype.prod_eq_single o fun a ha => by rw [Pi.single_eq_of_ne ha, zpow_zero],
    Pi.single_eq_same, zpow_one]
theorem atlas_ph_single (o : Option κ) (c : F.Idx) (y : CxPts p σ) :
    F.atlas.ph (Pi.single o 1) c y = F.ph₀ o c y := by
  simp [atlas_ph, Pi.single_apply]
theorem atlas_g_wt (a : κ) (c c' : F.Idx) (y : CxPts p σ) :
    F.atlas.g (wt a) c c' y = gv p σ (F.L a) (c.2.2 a) (c'.2.2 a) y := F.atlas_g_single _ c c' y
theorem atlas_ph_wt (a : κ) (c : F.Idx) (y : CxPts p σ) :
    F.atlas.ph (wt a) c y = (F.φ a).φ (c.2.2 a) y := F.atlas_ph_single _ c y
structure Reading (B : LB Y) (m : Option κ → ℤ) where

  isLB : B.IsLB

  u : F.Idx → B.ι → CxPts p σ → ℂ

  holo : ∀ c i, R.HoloOn ((F.atlas.chart c).source ∩ ptsIn p σ (B.U i)) (u c i)

  ne : ∀ c i y, y ∈ (F.atlas.chart c).source → y ∈ ptsIn p σ (B.U i) → u c i y ≠ 0

  compat : ∀ c c' i i' y, y ∈ (F.atlas.chart c).source → y ∈ (F.atlas.chart c').source →
    y ∈ ptsIn p σ (B.U i) → y ∈ ptsIn p σ (B.U i') →
    F.atlas.g m c c' y * u c' i' y = u c i y * gv p σ B i i' y
namespace Reading
variable {F} {A B : LB Y} {m m' : Option κ → ℤ} (r : F.Reading B m) {s t : B.ι → CxPts p σ → ℂ}
def read : (B.ι → CxPts p σ → ℂ) →ₗ[ℂ] (F.Idx → CxPts p σ → ℂ) where
  toFun s c y := r.u c (pick r.isLB y) y * s (pick r.isLB y) y
  map_add' _ _ := funext₂ fun _ _ => mul_add _ _ _
  map_smul' _ _ := funext₂ fun _ _ => mul_left_comm _ _ _
theorem g_self (m : Option κ → ℤ) (h : y ∈ (F.atlas.chart c).source) : F.atlas.g m c c y = 1 :=
  mul_left_cancel₀ (F.atlas.g_ne m c c y h h)
    ((F.atlas.g_cocycle m c c c y h h h).symm.trans (mul_one _).symm)
theorem read_eq (hs : s ∈ fibSec p σ B) (h : y ∈ (F.atlas.chart c).source) {i : B.ι}
    (hi : y ∈ ptsIn p σ (B.U i)) : r.read s c y = r.u c i y * s i y := by
  have e := r.compat c c i _ y h h hi (mem_pick r.isLB y)
  rw [g_self m h, one_mul] at e
  rw [hs.1 i _ y hi (mem_pick r.isLB y), ← mul_assoc, ← e]
  rfl
theorem isSec_read (hs : s ∈ R.holSec B) : F.atlas.IsSec m (r.read s) := by
  refine ⟨fun c => ?_, fun c c' y _ h h' => ?_⟩
  · have : R.HoloOn (F.atlas.chart c).source (r.read s c) :=
      holoOn_of_cover (fun i => isOpen_ptsIn (B.U i)) (fun y _ => ⟨_, mem_pick r.isLB y⟩) fun i =>
        ((r.holo c i).mul ((hs.2 i).mono inter_subset_right)).congr
          fun _ hy => r.read_eq hs.1 hy.1 hy.2
    exact (this.chart (F.atlas.chart c).open_source (F.refine.chart c)).mono
      fun _ hv => ⟨hv.1, (F.atlas.chart c).map_target hv.1⟩
  · have hi := mem_pick r.isLB y
    rw [r.read_eq hs.1 h hi, r.read_eq hs.1 h' hi, ← mul_assoc, r.compat c c' _ _ y h h' hi hi,
      gv_self r.isLB hi, mul_one]
theorem isSec_read_secVal (s : B.Sec) : F.atlas.IsSec m (r.read (secVal p σ s)) :=
  r.isSec_read (R.secVal_mem_holSec s)
def Isometric (φ : Weight p σ B) : Prop :=
  ∀ c i y, y ∈ (F.atlas.chart c).source → y ∈ ptsIn p σ (B.U i) →
    F.atlas.ph m c y = φ.φ i y + Real.log (‖r.u c i y‖ ^ 2)
variable {r} in

theorem Isometric.nsq_read {φ : Weight p σ B} (h : r.Isometric φ) (s : B.ι → CxPts p σ → ℂ)
    (y : CxPts p σ) : F.atlas.nsq m (r.read s) y = φ.nsq s y := by
  have hc := F.atlas.mem_pick y
  have hi := mem_pick r.isLB y
  rw [WeightedAtlas.nsq, h _ _ y hc hi]
  exact normSq_mul_exp (r.ne _ _ y hc hi) _ _
variable (F) in

def ofMem (a : κ) : F.Reading (F.L a) (wt a) where
  isLB := (F.φ a).isLB
  u c i := gv p σ (F.L a) (c.2.2 a) i
  holo _ _ := holoOn_ev_of_subset _ fun _ hy => mem_ptsIn_inf.2 ⟨mem_L hy.1 a, hy.2⟩
  ne _ _ _ h hi := gv_ne_zero (mem_L h a) hi
  compat c c' i i' y h h' hi hi' := by
    rw [atlas_g_wt, gv_mul (F.φ a).isLB (mem_L h a) (mem_L h' a) hi',
      gv_mul (F.φ a).isLB (mem_L h a) hi hi']
theorem isometric_ofMem (a : κ) : (ofMem F a).Isometric (F.φ a) := fun c i y h hi => by
  rw [atlas_ph_wt, (F.φ a).trans _ i y (mem_L h a) hi]
  exact (sub_add_cancel _ _).symm
variable (F) in

def canon (K : CanonLB p D) : F.Reading K.bundle F.atlas.kap where
  isLB := K.isLB
  u c a := rv σ (R.chart c.1).isFrame (K.isFrame a)
  holo _ _ := holoOn_ev_of_subset _ fun _ hy => mem_ptsIn_inf.2 ⟨mem_U hy.1, hy.2⟩
  ne _ _ _ h hi := rv_ne_zero _ _ (mem_U h) hi
  compat c c' i i' y h h' hi hi' := by
    rw [atlas_kap, atlas_g_single, gv_canon, rv_mul _ _ _ (mem_U h) hi hi']
    exact rv_mul _ _ _ (mem_U h) (mem_U h') hi'
variable (F) in

def triv : F.Reading (LB.triv Y) 0 where
  isLB := LB.isLB_triv Y
  u _ _ _ := 1
  holo _ _ _ := differentiableOn_const (1 : ℂ)
  ne _ _ _ _ _ := one_ne_zero
  compat _ _ _ _ _ _ _ hi _ := by
    rw [gv_self (LB.isLB_triv Y) hi, atlas_g]
    simp
def cast (h : m = m') : F.Reading B m' :=
  ⟨r.isLB, r.u, r.holo, r.ne, h ▸ r.compat⟩
@[simp] theorem read_cast (h : m = m') : (r.cast h).read = r.read := rfl
def tens (r' : F.Reading A m') (r : F.Reading B m) : F.Reading (tens A B) (m' + m) where
  isLB := isLB_tens r'.isLB r.isLB
  u c i y := r'.u c i.1 y * r.u c i.2 y
  holo c i := ((r'.holo c i.1).mono (inter_subset_inter_right _ (ptsIn_mono inf_le_left))).mul
    ((r.holo c i.2).mono (inter_subset_inter_right _ (ptsIn_mono inf_le_right)))
  ne c i y h hi := mul_ne_zero (r'.ne c _ y h (mem_ptsIn_inf.1 hi).1) (r.ne c _ y h (mem_ptsIn_inf.1 hi).2)
  compat c c' i i' y h h' hi hi' := by
    rw [F.atlas.g_add _ _ _ _ _ h h', gv_tens hi hi', mul_mul_mul_comm,
      r'.compat c c' i.1 i'.1 y h h' (mem_ptsIn_inf.1 hi).1 (mem_ptsIn_inf.1 hi').1,
      r.compat c c' i.2 i'.2 y h h' (mem_ptsIn_inf.1 hi).2 (mem_ptsIn_inf.1 hi').2, mul_mul_mul_comm]
variable {r} in

theorem Isometric.tens {r' : F.Reading A m'} {ψ : Weight p σ A} {φ : Weight p σ B}
    (h' : r'.Isometric ψ) (h : r.Isometric φ) : (r'.tens r).Isometric (ψ.tens φ) :=
  fun c i y hc hi => by
  have e := mem_ptsIn_inf.1 hi
  rw [F.atlas.ph_add _ _ _ _ hc, h' c _ y hc e.1, h c _ y hc e.2]
  simp only [Reading.tens, Weight.tens, log_normSq_mul (r'.ne c _ y hc e.1) (r.ne c _ y hc e.2)]
  ring
def zpow (n : ℤ) : F.Reading (LB.LinComb B (K := PUnit) (fun _ => 𝟙 Y) fun _ => n) (n • m) where
  isLB := Semi.LB.isLB_linComb r.isLB _ _
  u c j y := r.u c (j PUnit.unit) y ^ n
  holo c j := ((r.holo c _).zpow (fun y hy => r.ne c _ y hy.1 hy.2) n).mono
    fun _ hy => ⟨hy.1, mem_pow_iff.1 hy.2⟩
  ne c j y h hj := zpow_ne_zero _ (r.ne c _ y h (mem_pow_iff.1 hj))
  compat c c' j j' y h h' hj hj' := by
    rw [gv_pow (mem_pow_iff.1 hj) (mem_pow_iff.1 hj'), ← mul_zpow,
      ← r.compat c c' _ _ y h h' (mem_pow_iff.1 hj) (mem_pow_iff.1 hj'), mul_zpow, atlas_g, atlas_g,
      ← Finset.prod_zpow]
    simp only [Pi.smul_apply, smul_eq_mul, mul_comm n, zpow_mul]
abbrev pow (n : ℕ) : F.Reading (lbPow B n) ((n : ℤ) • m) := r.zpow n
variable {r} in

theorem Isometric.zpow {φ : Weight p σ B} (h : r.Isometric φ) (n : ℤ) :
    (r.zpow n).Isometric (φ.zpow n) := fun c j y hc hj => by
  have e := h c _ y hc (mem_pow_iff.1 hj)
  rw [φ.zpow_φ n j y, show (r.zpow n).u c j y = r.u c (j PUnit.unit) y ^ n from rfl, log_normSq_zpow,
    ← mul_add, ← e, atlas_ph, atlas_ph, Finset.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc]
theorem u_mul_inv_iso {w : LB.Iso B A} (hw : w.IsGen) (h : y ∈ (F.atlas.chart c).source)
    (h' : y ∈ (F.atlas.chart c').source) {a a' : A.ι} {b b' : B.ι} (ha : y ∈ ptsIn p σ (A.U a))
    (ha' : y ∈ ptsIn p σ (A.U a')) (hb : y ∈ ptsIn p σ (B.U b)) (hb' : y ∈ ptsIn p σ (B.U b')) :
    F.atlas.g m c c' y * (r.u c' b' y * (ev p σ _ (w.s (a', b')).val y)⁻¹) =
      r.u c b y * (ev p σ _ (w.s (a, b)).val y)⁻¹ * gv p σ A a a' y := by
  have e := ev_iso_rel hw hb hb' ha ha'
  have h₁ := ev_iso_ne_zero w hb ha
  have h₂ := ev_iso_ne_zero w hb' ha'
  rw [← mul_assoc, r.compat c c' b b' y h h' hb hb', ← (mul_inv_eq_iff_eq_mul₀ h₂).2 e]
  field_simp
def ofIso (hA : A.IsLB) (w : LB.Iso B A) (hw : w.IsGen) : F.Reading A m where
  isLB := hA
  u c a y := r.u c (pick r.isLB y) y * (ev p σ _ (w.s (a, pick r.isLB y)).val y)⁻¹
  holo c a := holoOn_of_cover (fun b => isOpen_ptsIn (B.U b)) (fun y _ => ⟨_, mem_pick r.isLB y⟩)
    fun b => (((r.holo c b).mono fun _ hy => ⟨hy.1.1, hy.2⟩).mul
      ((holoOn_ev_of_subset (w.s (a, b)).val fun _ hy => mem_ptsIn_inf.2 ⟨hy.1.2, hy.2⟩).inv
        fun _ hy => ev_iso_ne_zero w hy.2 hy.1.2)).congr fun y hy => by
      have := r.u_mul_inv_iso hw hy.1.1 hy.1.1 hy.1.2 hy.1.2 hy.2 (mem_pick r.isLB y)
      rwa [g_self m hy.1.1, gv_self hA hy.1.2, one_mul, mul_one] at this
  ne c a y h ha := mul_ne_zero (r.ne c _ y h (mem_pick _ y))
    (inv_ne_zero (ev_iso_ne_zero w (mem_pick _ y) ha))
  compat c c' a a' y h h' ha ha' := r.u_mul_inv_iso hw h h' ha ha' (mem_pick _ y) (mem_pick _ y)
end Reading
end WeightFamily
namespace CxPts
variable (σ)
end CxPts
namespace ProjAn
open ProjSpace
variable (k σ) (N : ℕ)
instance smooth : SmoothOfRelativeDimension N (PSpace.str k N) :=
  Adelic.smoothOfRelativeDimension_pspace k N
instance proper : IsProper (PSpace.str k N) := isProper_str k N
instance compact : CompactSpace (CxPts (PSpace.str k N) σ) := compactSpace_pSpace σ N
def fsO1 : Weight (PSpace.str k N) σ (O1 k N) :=
  Weight.fsBasis _ σ (O1_isLB k N) (coord k N) (iSup_nonzeroLocus_coord k N) 1 (by simp)
variable (K : CanonLB (PSpace.str k N) N)
theorem noCommonZero_jac : Weight.NoCommonZero fun _ : Unit =>
    secVal (PSpace.str k N) σ (K.jacSec (coord k N)) :=
  fun c _ h => ⟨(), ev_ne_zero h (isUnit_jacSec_coord k N K c)⟩
def canonWeight : Weight (PSpace.str k N) σ K.bundle :=
  Weight.cancel K.isLB (Weight.fs (K.isLB_adj (O1_isLB k N) _) _ (fun _ => secVal_mem _)
    (noCommonZero_jac k σ N K)) ((fsO1 k σ N).pow (N + 1))
def family (R : AnRead (PSpace.str k N) σ N) : WeightFamily R Unit where
  K := K
  φK := canonWeight k σ N K
  smoothK := Weight.IsSmooth.cancel _
    (Weight.isSmooth_fs _ (fun _ => R.secVal_mem_holSec _) (noCommonZero_jac k σ N K))
    ((Weight.isSmooth_fsBasis _ _ _ _ _).zpow _)
  L _ := O1 k N
  φ _ := fsO1 k σ N
  smooth _ := Weight.isSmooth_fsBasis _ _ _ _ _
def atlas : WeightedAtlas N (CxPts (PSpace.str k N) σ)
    (family k σ N (.all _ _) (.all _ σ N)).Idx (Option Unit → ℤ) :=
  (family k σ N (.all _ _) (.all _ σ N)).atlas
example (R : AnRead (PSpace.str k N) σ N) (y : CxPts (PSpace.str k N) σ) :
    let F := family k σ N K R
    let w := fun a => (WeightFamily.Reading.ofMem F ()).read (secVal _ σ (coord k N a))
    (∀ a, F.atlas.IsSec (WeightFamily.wt ()) (w a)) ∧ F.atlas.sqn (WeightFamily.wt ()) w y = 1 := by
  intro F w
  refine ⟨fun a => WeightFamily.Reading.isSec_read_secVal _ _, ?_⟩
  have e (a) : Weight.combVal (PSpace.str k N) σ (coord k N) 1 a = secVal _ σ (coord k N a) := by
    simp [Weight.combVal, Matrix.one_apply]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (Weight.sum_nsq_fs (hB := O1_isLB k N)
    (he := fun a => e a ▸ secVal_mem _)
    (h := Weight.noCommonZero_combVal (iSup_nonzeroLocus_coord k N) (M := 1) (by simp)) y)
  rw [e]
  exact (WeightFamily.Reading.isometric_ofMem (F := F) ()).nsq_read _ y
example (R : AnRead (PSpace.str k N) σ N) :
    R.topInt K ((fsO1 k σ N).pow (N + 1)) (secVal _ σ (K.jacSec (coord k N))) < ⊤ :=
  AnRead.topInt_lt_top K ((Weight.isSmooth_fsBasis _ _ _ _ _).zpow _) (R.secVal_mem_holSec _)
end ProjAn
example (R : AnRead (CanonLB.affStr k D) σ D) (y : CxPts (CanonLB.affStr k D) σ) :
    ∃ c : AlgChart (CanonLB.affStr k D) σ D, y ∈ c.e.source ∧
      (∀ z ∈ c.e.source, ∀ a, c.e z a = ev _ σ ⊤ (CanonLB.polyFn (MvPolynomial.X a)) z) ∧
      ∀ A, MeasurableSet A → A ⊆ c.e.source →
        R.topMeasure (CanonLB.affineSpace k D) (Weight.ofFun fun _ => 0) (fun _ _ => 1) A =
          2 ^ D * volume (c.e '' A) := by
  have he : MvPolynomial.eval₂Hom (algX (CanonLB.affStr k D) ⊤)
      (fun a => CanonLB.polyFn (MvPolynomial.X a)) = CanonLB.polyFn :=
    MvPolynomial.ringHom_ext (fun a => (MvPolynomial.eval₂Hom_C _ _ a).trans
      (RingHom.congr_fun (CanonLB.polyFn_comp k D) a).symm) fun a => MvPolynomial.eval₂Hom_X' _ _ a
  have het : (MvPolynomial.eval₂Hom (algX (CanonLB.affStr k D) ⊤)
      (fun a => CanonLB.polyFn (MvPolynomial.X a))).Etale := by
    rw [he]
    exact RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin D) k))).inv)
  obtain ⟨⟨e, U, hU, x, hx, h₁, h₂, h₃⟩, hy, hU', hx'⟩ := AlgChart.exists_of_etale
    (isAffineOpen_top _) _ het (mem_ptsIn_top (y := y))
  dsimp only at hU'
  subst hU'
  dsimp only at hx'
  subst hx'
  have : Smooth (CanonLB.affStr k D) := SmoothOfRelativeDimension.smooth D _
  refine ⟨_, hy, h₂, fun A hA h => ?_⟩
  rw [R.topMeasure_apply _ _ _ _ hA h, ← setLIntegral_const]
  refine lintegral_congr fun v => ?_
  have hr (z : CxPts (CanonLB.affStr k D) σ) :
      rv σ (CanonLB.isFrame_dX k D) (CanonLB.isFrame_dX k D) z = 1 :=
    (congrFun (gv_canon (CanonLB.affineSpace k D) PUnit.unit PUnit.unit) z).symm.trans
      (gv_self (CanonLB.affineSpace k D).isLB mem_ptsIn_top)
  have : (2 : ℝ≥0∞) ^ D = ENNReal.ofReal (2 ^ D * (‖(1 : ℂ) * 1‖ ^ 2 * Real.exp (-0))) := by
    simp [ENNReal.ofReal_pow]
  rw [this]
  exact congrArg (fun z : ℂ => ENNReal.ofReal (2 ^ D * (‖z * 1‖ ^ 2 * Real.exp (-0)))) (hr (e.symm v))
end GlobalTheory


