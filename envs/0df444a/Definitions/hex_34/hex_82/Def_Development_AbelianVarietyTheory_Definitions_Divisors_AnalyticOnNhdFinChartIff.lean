-- Prove2me | Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T07:53:25.610691+00:00
-- url     : https://prove2.me/theorems/348262df-14b9-58be-9b07-12ba70f300aa
-- title:
--   Analytic On Nhd Fin Chart Iff
-- statement:
--   Definitions and structural lemmas for Analytic On Nhd Fin Chart Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AnalyticOnNhdFinChartIff.lean

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Theorems.hex_2e.hex_27.Thm_GlobalTheory_AlgChart_holo_trans
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_48.hex_37.Thm_GlobalTheory_AnRead_exists_finite
import Theorems.hex_0a.hex_87.Thm_GlobalTheory_AnRead_holoOn_iff
import Theorems.hex_6f.hex_6c.Thm_GlobalTheory_AnRead_smoothOn_iff
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_12.hex_77.Thm_GlobalTheory_ProjAn_fubiniStudyWeight_projPoint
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
import Theorems.hex_f7.hex_68.Thm_GlobalTheory_SCV_analyticOnNhd_iff_differentiableOn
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
import Theorems.hex_9f.hex_8f.Thm_GlobalTheory_Weight_nsq_eq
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
import Theorems.hex_45.hex_7b.Thm_P2M_ReciprocityTheory_AnForm_M_hessC_const_mul__03a5d330ff52
import Theorems.hex_86.hex_a1.Thm_ReciprocityTheory_AnForm_A_hessC_sum_normSq
import Theorems.hex_1e.hex_31.Thm_ReciprocityTheory_AnForm_A_mdisc_const
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open ReciprocityTheory.L2DbarEstimates (V leviV)
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff
namespace GlobalTheory
open CxPts
namespace FinChart
variable {D : ℕ}
abbrev toV (D : ℕ) : (Fin D → ℂ) ≃L[ℝ] V D :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin D => ℂ).symm
end FinChart
open FinChart
section SameForm
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {P Q T : LocPot X}
def SameForm (A : FinHolAtlas e X) (P Q : LocPot X) : Prop :=
  ∀ j, ∀ y ∈ (A.chart j).target, hessC (P.φ ((A.chart j).symm y) ∘ (A.chart j).symm) y =
    hessC (Q.φ ((A.chart j).symm y) ∘ (A.chart j).symm) y
namespace SameForm
theorem symm (h : SameForm A P Q) : SameForm A Q P := fun j y hy => (h j y hy).symm
theorem trans (h : SameForm A P Q) (h' : SameForm A Q T) : SameForm A P T :=
  fun j y hy => (h j y hy).trans (h' j y hy)
variable {Φ Ψ : Fin e → LocPot X} (h : ∀ i, SameForm A (Φ i) (Ψ i))
include h
end SameForm
end SameForm
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
namespace AlgChart
variable (c c' : AlgChart p σ D) {S : Set (CxPts p σ)} {y : CxPts p σ}
def finChart : OpenPartialHomeomorph (CxPts p σ) (Fin D → ℂ) :=
  c.e.transHomeomorph (EuclideanSpace.equiv (Fin D) ℂ).toHomeomorph
@[simp] theorem finChart_source : c.finChart.source = c.e.source := rfl
@[simp] theorem finChart_apply (y : CxPts p σ) (a : Fin D) : c.finChart y a = c.e y a := rfl
theorem analyticOnNhd_finChart_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (hS : IsOpen S) (f : CxPts p σ → E) :
    AnalyticOnNhd ℂ (f ∘ c.finChart.symm) (c.finChart.target ∩ c.finChart.symm ⁻¹' S) ↔
      DifferentiableOn ℂ (f ∘ c.e.symm) (c.e.target ∩ c.e.symm ⁻¹' S) :=
  (SCV.analyticOnNhd_iff_differentiableOn (c.finChart.isOpen_inter_preimage_symm hS)).trans
    ((EuclideanSpace.equiv (Fin D) ℂ).symm.comp_right_differentiableOn_iff (f := f ∘ c.e.symm)
      (s := c.e.target ∩ c.e.symm ⁻¹' S))
theorem contDiffOn_finChart_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : WithTop ℕ∞) (S : Set (CxPts p σ)) (f : CxPts p σ → E) :
    ContDiffOn ℝ n (f ∘ c.finChart.symm) (c.finChart.target ∩ c.finChart.symm ⁻¹' S) ↔
      ContDiffOn ℝ n (f ∘ c.e.symm) (c.e.target ∩ c.e.symm ⁻¹' S) :=
  (toV D).contDiffOn_comp_iff (f := f ∘ c.e.symm) (s := c.e.target ∩ c.e.symm ⁻¹' S)
theorem analyticOnNhd_trans : AnalyticOnNhd ℂ (c'.finChart ∘ c.finChart.symm)
    (c.finChart.target ∩ c.finChart.symm ⁻¹' c'.finChart.source) :=
  (c.analyticOnNhd_finChart_iff c'.e.open_source _).2
    ((EuclideanSpace.equiv (Fin D) ℂ).differentiable.comp_differentiableOn (c.holo_trans c'))
end AlgChart
def IsAlgAtlas (A : FinHolAtlas D (CxPts p σ)) : Prop :=
  ∀ j, ∃ c : AlgChart p σ D, A.chart j = c.finChart
namespace AnRead
variable (R : AnRead p σ D)
def finAtlasOf (s : Finset R.ι) (hs : ∀ y, ∃ i ∈ s, y ∈ (R.chart i).e.source) :
    FinHolAtlas D (CxPts p σ) where
  n := s.card
  chart j := (R.chart (s.equivFin.symm j)).finChart
  cover y := by
    obtain ⟨i, hi, hy⟩ := hs y
    exact ⟨s.equivFin ⟨i, hi⟩, by rwa [Equiv.symm_apply_apply]⟩
  holo _ _ := AlgChart.analyticOnNhd_trans _ _
def finAtlas [CompactSpace (CxPts p σ)] : FinHolAtlas D (CxPts p σ) :=
  R.finAtlasOf R.exists_finite.choose R.exists_finite.choose_spec
theorem isAlgAtlas_finAtlasOf (s : Finset R.ι) (hs) : IsAlgAtlas (R.finAtlasOf s hs) :=
  fun _ => ⟨_, rfl⟩
theorem isAlgAtlas_finAtlas [CompactSpace (CxPts p σ)] : IsAlgAtlas R.finAtlas :=
  R.isAlgAtlas_finAtlasOf _ _
end AnRead
namespace IsAlgAtlas
variable {A A' : FinHolAtlas D (CxPts p σ)} (hA : IsAlgAtlas A) {S : Set (CxPts p σ)}
include hA
def anRead : AnRead p σ D where
  ι := Fin A.n
  chart j := (hA j).choose
  cover y := (A.cover y).imp fun j hj => by rwa [(hA j).choose_spec] at hj
theorem chart_eq (j : Fin A.n) : A.chart j = (hA.anRead.chart j).finChart := (hA j).choose_spec
theorem holoOn_iff (R : AnRead p σ D) (hS : IsOpen S) {f : CxPts p σ → ℂ} :
    A.HoloOn S f ↔ R.HoloOn S f :=
  Iff.trans (forall_congr' fun j => by
    rw [hA.chart_eq j]
    exact AlgChart.analyticOnNhd_finChart_iff _ hS f) (AnRead.holoOn_iff hA.anRead R hS)
theorem smoothOn_iff (R : AnRead p σ D) (hS : IsOpen S) {f : CxPts p σ → ℝ} :
    A.SmoothOn S f ↔ R.SmoothOn S f :=
  Iff.trans (forall_congr' fun j => by
    rw [hA.chart_eq j]
    exact AlgChart.contDiffOn_finChart_iff _ _ S f) (AnRead.smoothOn_iff hA.anRead R hS)
end IsAlgAtlas
namespace AnRead
variable (R R' : AnRead p σ D) {S : Set (CxPts p σ)}
variable {R} in

theorem HoloOn.exists_log {g : CxPts p σ → ℂ} (h : R.HoloOn S g) (hS : IsOpen S) {y : CxPts p σ}
    (hy : y ∈ S) (h0 : g y ≠ 0) : ∃ W, IsOpen W ∧ y ∈ W ∧ W ⊆ S ∧ ∃ G : CxPts p σ → ℂ,
      R.HoloOn W G ∧ ∀ z ∈ W, (G z).re = Real.log ‖g z‖ := by
  refine ⟨S ∩ (fun z => g z * (g y)⁻¹) ⁻¹' Complex.slitPlane, ((h.continuousOn hS).mul
    continuousOn_const).isOpen_inter_preimage hS Complex.isOpen_slitPlane, ⟨hy, ?_⟩, inter_subset_left,
    fun z => Complex.log (g z * (g y)⁻¹) + Real.log ‖g y‖, fun i => ?_, fun z hz => ?_⟩
  · simp [mul_inv_cancel₀ h0]
  · exact (DifferentiableOn.clog ((h.mono inter_subset_left i).mul_const _)
      fun _ hv => hv.2.2).add_const _
  · have hz0 : g z ≠ 0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hz.2)
    rw [Complex.add_re, Complex.log_re, Complex.ofReal_re, ← div_eq_mul_inv, norm_div,
      Real.log_div (norm_ne_zero_iff.2 hz0) (norm_ne_zero_iff.2 h0), sub_add_cancel]
variable [CompactSpace (CxPts p σ)]
end AnRead
namespace Weight
open AnRead
variable {R : AnRead p σ D} {A : FinHolAtlas D (CxPts p σ)} {B B' : LB Y}
def locPot (φ : Weight p σ B) : LocPot (CxPts p σ) where
  U x := ptsIn p σ (B.U (pick φ.isLB x))
  isOpen_U _ := isOpen_ptsIn _
  mem_U := mem_pick φ.isLB
  φ x y := φ.φ (pick φ.isLB x) y / 2
def locSec (φ : Weight p σ B) (s : B.ι → CxPts p σ → ℂ) : CxPts p σ → CxPts p σ → ℂ :=
  fun x => s (pick φ.isLB x)
variable {φ : Weight p σ B}
theorem locPot_φ (x y : CxPts p σ) : φ.locPot.φ x y = φ.φ (pick φ.isLB x) y / 2 := rfl
variable (φ) in

theorem half_eq {i j : B.ι} {y : CxPts p σ} (hi : y ∈ ptsIn p σ (B.U i))
    (hj : y ∈ ptsIn p σ (B.U j)) : φ.φ i y / 2 = φ.φ j y / 2 + Real.log ‖gv p σ B i j y‖ := by
  rw [φ.trans i j y hi hj, Real.log_pow]
  push_cast
  ring
variable (φ R) in

theorem exists_half_eq {i j : B.ι} {y : CxPts p σ} (hi : y ∈ ptsIn p σ (B.U i))
    (hj : y ∈ ptsIn p σ (B.U j)) : ∃ W, IsOpen W ∧ y ∈ W ∧ ∃ G : CxPts p σ → ℂ,
      R.HoloOn W G ∧ ∀ z ∈ W, φ.φ i z / 2 = φ.φ j z / 2 + (G z).re := by
  obtain ⟨W, hW, hy, hs, G, hG, e⟩ := (R.holoOn_ev _ (B.g i j).val).exists_log (isOpen_ptsIn _)
    (mem_ptsIn_inf.2 ⟨hi, hj⟩) (gv_ne_zero hi hj)
  exact ⟨W, hW, hy, G, hG, fun z hz => by
    rw [e z hz, φ.half_eq (mem_ptsIn_inf.1 (hs hz)).1 (mem_ptsIn_inf.1 (hs hz)).2, CxPts.gv]⟩
theorem IsSmooth.isPotential (h : φ.IsSmooth R) (hA : IsAlgAtlas A) : IsPotential A φ.locPot := by
  refine ⟨fun x => (hA.smoothOn_iff R (isOpen_ptsIn _)).2 fun c => (h _ c).div_const 2,
    fun x x' y hy => ?_⟩
  obtain ⟨W, hW, hy, G, hG, e⟩ := φ.exists_half_eq R hy.1 hy.2
  exact ⟨W, hW, hy, G, (hA.holoOn_iff R hW).2 hG, fun z hz => sub_eq_iff_eq_add'.2 (e z hz.1.1)⟩
variable (φ) in

theorem norm_mul_exp_eq_sqrt {s : B.ι → CxPts p σ → ℂ} (hs : s ∈ fibSec p σ B) {i : B.ι}
    {y : CxPts p σ} (hi : y ∈ ptsIn p σ (B.U i)) :
    ‖s i y‖ * Real.exp (-(φ.φ i y / 2)) = √(φ.nsq s y) := by
  rw [φ.nsq_eq hs hi, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), ← Real.exp_half,
    neg_div]
variable (φ) in

theorem isSection_of_isAlgAtlas (hA : IsAlgAtlas A) {s : B.ι → CxPts p σ → ℂ}
    (hs : s ∈ R.holSec B) : IsSection A φ.locPot (φ.locSec s) :=
  ⟨fun _ => (hA.holoOn_iff R (isOpen_ptsIn _)).2 (hs.2 _), fun _ _ _ hy =>
    (φ.norm_mul_exp_eq_sqrt hs.1 hy.1).trans (φ.norm_mul_exp_eq_sqrt hs.1 hy.2).symm⟩
variable [CompactSpace (CxPts p σ)]
theorem isPotential_locPot (h : φ.IsSmooth R) : IsPotential R.finAtlas φ.locPot :=
  h.isPotential R.isAlgAtlas_finAtlas
variable (φ) in

theorem isSection_locSec {s : B.ι → CxPts p σ → ℂ} (hs : s ∈ R.holSec B) :
    IsSection R.finAtlas φ.locPot (φ.locSec s) := φ.isSection_of_isAlgAtlas R.isAlgAtlas_finAtlas hs
end Weight
namespace ProjAn
open ProjSpace
variable (k σ) (N : ℕ)
def finAtlas : FinHolAtlas N (CxPts (PSpace.str k N) σ) := (AnRead.all _ σ N).finAtlas
example : IsPotential (finAtlas k σ N) (fsO1 k σ N).locPot ∧ ∀ a,
    IsSection (finAtlas k σ N) (fsO1 k σ N).locPot
      ((fsO1 k σ N).locSec (secVal _ σ (coord k N a))) :=
  ⟨Weight.isPotential_locPot (Weight.isSmooth_fsBasis _ _ _ _ _),
    fun _ => Weight.isSection_locSec _ (AnRead.secVal_mem_holSec _ _)⟩
example : ∃ j, ((finAtlas k σ N).chart j).target.Nonempty := by
  obtain ⟨j, hj⟩ := (finAtlas k σ N).cover (projPt σ ⟨fun _ => 1, by
    rw [Ideal.eq_top_iff_one]; exact Ideal.subset_span ⟨0, rfl⟩⟩)
  exact ⟨j, _, OpenPartialHomeomorph.map_source _ hj⟩
example (x : CxPts (PSpace.str k N) σ) (v : Unimodular ℂ N) (i : Fin (N + 1))
    (e : pick (fsO1 k σ N).isLB x = i) (hi : v.1 i ≠ 0) :
    (fsO1 k σ N).locPot.φ x (projPt σ v) = Real.log √(∑ a, ‖v.1 a / v.1 i‖ ^ 2) := by
  rw [Weight.locPot_φ, e, fubiniStudyWeight_projPoint k σ N v i hi,
    Real.log_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
end ProjAn
example (y : CxPts p σ) : logNormSec (Weight.ofFun fun _ : CxPts p σ => Real.log 4).locPot
    ((Weight.ofFun fun _ => Real.log 4).locSec fun _ _ => 1) y = -Real.log 2 := by
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  simp [logNormSec, Weight.locPot, Weight.locSec, Weight.ofFun, this]
example (z : Fin 1 → ℂ) :
    maDens (fun _ v => (∑ a, Complex.normSq (v a)) / 2) z = 1 / Real.pi := by
  have e : (fun v : Fin 1 → ℂ => (∑ a, Complex.normSq (v a)) / 2) =
      fun v => 2⁻¹ * ∑ a, Complex.normSq (v a) := funext fun _ => div_eq_inv_mul _ _
  rw [maDens, ReciprocityTheory.AnForm.A.mdisc_const, e, hessC_const_mul',
    ReciprocityTheory.AnForm.A.hessC_sum_normSq]
  simp
  ring
end GlobalTheory


