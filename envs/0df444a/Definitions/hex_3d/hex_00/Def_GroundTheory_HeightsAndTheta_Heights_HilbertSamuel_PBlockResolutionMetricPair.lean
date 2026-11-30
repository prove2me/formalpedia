-- Prove2me | Definitions.hex_3d.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionMetricPair
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionMetricPair
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:58:42.577875+00:00
-- url     : https://prove2.me/theorems/3d000022-99e7-5ba7-89ca-48de14f953d1
-- title:
--   PBlock Resolution Metric Pair
-- statement:
--   Definitions and structural lemmas for PBlock Resolution Metric Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionMetricPair.lean

import Mathlib
import Definitions.hex_51.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionMetricPair
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_30.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgePot
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_0e.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStA
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter
  Topology Set
open scoped ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace BlockResolutionMetricPair
section Refine
variable {e : ℕ} {X : Type} [TopologicalSpace X]
abbrev refine (A : FinHolAtlas e X) {m : ℕ} (j : Fin m → Fin A.n) (V : Fin m → Set X)
    (hV : ∀ i, IsOpen (V i)) (hcov : ∀ x, ∃ i, x ∈ (A.chart (j i)).source ∩ V i) : FinHolAtlas e X where
  n := m
  chart i := (A.chart (j i)).restrOpen (V i) (hV i)
  cover := hcov
  holo i k := (A.holo (j i) (j k)).mono fun _ hy => ⟨hy.1.1, hy.2.1⟩
variable (A : FinHolAtlas e X) {m : ℕ} (j : Fin m → Fin A.n) (V : Fin m → Set X)
    (hV : ∀ i, IsOpen (V i)) (hcov : ∀ x, ∃ i, x ∈ (A.chart (j i)).source ∩ V i)
theorem mem_refine_source {i : Fin m} {x : X} :
    x ∈ ((refine A j V hV hcov).chart i).source ↔ x ∈ (A.chart (j i)).source ∧ x ∈ V i := Iff.rfl
theorem mem_refine_target {i : Fin m} {y : Fin e → ℂ} :
    y ∈ ((refine A j V hV hcov).chart i).target ↔ y ∈ (A.chart (j i)).target ∧ (A.chart (j i)).symm y ∈ V i :=
  Iff.rfl
theorem lintegral_chart [MeasurableSpace X] [BorelSpace X] (c : OpenPartialHomeomorph X (Fin e → ℂ))
    (μ : Measure X) (ν : (Fin e → ℂ) → ℝ) (hνc : ContinuousOn ν c.target)
    (hν : ∀ S : Set X, MeasurableSet S → S ⊆ c.source →
      μ S = ∫⁻ y in c.target ∩ c.symm ⁻¹' S, ENNReal.ofReal (ν y))
    {W : Set X} (hW : IsOpen W) (g : X → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in c.source ∩ W, g x ∂μ = ∫⁻ y in c.target ∩ c.symm ⁻¹' W, g (c.symm y) * ENNReal.ofReal (ν y) := by
  set T := c.target ∩ c.symm ⁻¹' W with hT
  have hTm : MeasurableSet T := (c.isOpen_inter_preimage_symm hW).measurableSet
  have hsymm : AEMeasurable c.symm (volume.restrict T) :=
    (c.continuousOn_symm.mono inter_subset_left).aemeasurable hTm
  have hdens : AEMeasurable (fun y => ENNReal.ofReal (ν y)) (volume.restrict T) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hνc.mono inter_subset_left).aemeasurable hTm)
  have hsymm' : AEMeasurable c.symm ((volume.restrict T).withDensity fun y => ENNReal.ofReal (ν y)) :=
    hsymm.mono_ac (withDensity_absolutelyContinuous _ _)
  have hmeas : μ.restrict (c.source ∩ W) =
      ((volume.restrict T).withDensity fun y => ENNReal.ofReal (ν y)).map c.symm := by
    ext S hS
    rw [Measure.restrict_apply hS, Measure.map_apply_of_aemeasurable hsymm' hS, withDensity_apply',
      Measure.restrict_restrict' hTm,
      hν _ (hS.inter (c.open_source.inter hW).measurableSet) (inter_subset_right.trans inter_subset_left)]
    have hset : c.target ∩ c.symm ⁻¹' (S ∩ (c.source ∩ W)) = c.symm ⁻¹' S ∩ T := by
      ext y
      constructor
      · rintro ⟨hyt, hyS, -, hyW⟩
        exact ⟨hyS, hyt, hyW⟩
      · rintro ⟨hyS, hyt, hyW⟩
        exact ⟨hyt, hyS, c.map_target hyt, hyW⟩
    rw [hset]
  rw [hmeas, lintegral_map' hg.aemeasurable hsymm',
    lintegral_withDensity_eq_lintegral_mul₀ (g := fun a => g (c.symm a)) hdens (hg.comp_aemeasurable hsymm)]
  refine lintegral_congr fun y => ?_
  simp [mul_comm]
end Refine
section Torus
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
theorem prod_norm_unitDeg (c : K → ℂ) (k₀ : K) : ∏ k, ‖c k‖ ^ unitDeg k₀ k = ‖c k₀‖ := by
  rw [Fintype.prod_eq_single k₀ fun k hk => by simp [unitDeg, hk]]
  simp [unitDeg]
omit [DecidableEq K] [∀ k, Fintype (ι k)] in

theorem isOpen_blockNonzero : IsOpen {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  exact isOpen_iInter_of_finite fun k => isOpen_iUnion fun i =>
    isOpen_ne_fun (continuous_apply _) continuous_const
def blockRatio (k₀ : K) (z z' : (Σ k, ι k) → ℂ) : ℂ :=
  if h : ∃ i : ι k₀, z' ⟨k₀, i⟩ ≠ 0 then z ⟨k₀, h.choose⟩ / z' ⟨k₀, h.choose⟩ else 1
theorem blockRatio_eq {k₀ : K} {z' : (Σ k, ι k) → ℂ} (c : K → ℂ) (h : ∃ i : ι k₀, z' ⟨k₀, i⟩ ≠ 0) :
    blockRatio k₀ (fun p => c p.1 * z' p) z' = c k₀ := by
  rw [blockRatio, dif_pos h]
  exact mul_div_cancel_right₀ _ h.choose_spec
theorem blockRatio_eq_div {k₀ : K} {z z' : (Σ k, ι k) → ℂ} (hzz : SameOrbit z z') {i : ι k₀}
    (hi : z' ⟨k₀, i⟩ ≠ 0) : blockRatio k₀ z z' = z ⟨k₀, i⟩ / z' ⟨k₀, i⟩ := by
  obtain ⟨c, -, rfl⟩ := hzz
  rw [blockRatio_eq c ⟨i, hi⟩]
  exact (mul_div_cancel_right₀ _ hi).symm
end Torus
section Datum
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMBlockDatum D K ι Ω)
def nbhd (x : d.R.X) : Set d.R.X := d.R.U x ∩ (d.R.A.chart (chartIdx d.R.A x)).source
variable {r : ℕ} (pt : Fin r → d.R.X) (hcov : ∀ x, ∃ i, x ∈ nbhd d (pt i))
abbrev atlas : FinHolAtlas D d.R.X :=
  refine d.R.A (fun i => chartIdx d.R.A (pt i)) (fun i => d.R.U (pt i)) (fun i => d.R.isOpen_U (pt i))
    fun x => (hcov x).imp fun _ hx => ⟨hx.2, hx.1⟩
theorem mem_atlas_source {i : Fin r} {x : d.R.X} (hx : x ∈ ((atlas d pt hcov).chart i).source) :
    x ∈ d.R.U (pt i) :=
  ((mem_refine_source _ _ _ _ _).1 hx).2
theorem mem_atlas_target {i : Fin r} {y : Fin D → ℂ} (hy : y ∈ ((atlas d pt hcov).chart i).target) :
    y ∈ (d.R.A.chart (chartIdx d.R.A (pt i))).target ∧
      ((atlas d pt hcov).chart i).symm y ∈ d.R.U (pt i) :=
  (mem_refine_target _ _ _ _ _).1 hy
theorem sameOrbit_lift {i k : Fin r} {x : d.R.X} (hi : x ∈ ((atlas d pt hcov).chart i).source)
    (hk : x ∈ ((atlas d pt hcov).chart k).source) :
    SameOrbit (d.R.lift (pt i) x) (d.R.lift (pt k) x) :=
  d.R.compat _ _ x ⟨mem_atlas_source d pt hcov hi, mem_atlas_source d pt hcov hk⟩
theorem lift_mem {i : Fin r} {x : d.R.X} (hi : x ∈ ((atlas d pt hcov).chart i).source) :
    d.R.lift (pt i) x ∈ mcPts (mCoordIdeal d.y) :=
  d.R.mem _ x (mem_atlas_source d pt hcov hi)
theorem analyticAt_lift (i k : Fin r) {y : Fin D → ℂ} (hy : y ∈ ((atlas d pt hcov).chart k).target)
    (hU : ((atlas d pt hcov).chart k).symm y ∈ d.R.U (pt i)) :
    AnalyticAt ℂ (fun y p => d.R.lift (pt i) (((atlas d pt hcov).chart k).symm y) p) y :=
  analyticAt_pi_iff.2 fun p =>
    d.R.holo (pt i) p (chartIdx d.R.A (pt k)) y ⟨(mem_atlas_target d pt hcov hy).1, hU⟩
def bundle : HolLineBundle (atlas d pt hcov) where
  g i k x := blockRatio d.k₀ (d.R.lift (pt i) x) (d.R.lift (pt k) x)
  holo i k := by
    intro l y hy
    have hS : IsOpen (((atlas d pt hcov).chart l).target ∩ ((atlas d pt hcov).chart l).symm ⁻¹'
        (((atlas d pt hcov).chart i).source ∩ ((atlas d pt hcov).chart k).source)) :=
      ((atlas d pt hcov).chart l).isOpen_inter_preimage_symm
        (((atlas d pt hcov).chart i).open_source.inter ((atlas d pt hcov).chart k).open_source)
    obtain ⟨hyt, hyi, hyk⟩ := hy
    obtain ⟨p, hp⟩ := (lift_mem d pt hcov hyk).1 d.k₀
    have f1 := analyticAt_pi_iff.1 (analyticAt_lift d pt hcov i l hyt (mem_atlas_source d pt hcov hyi))
      ⟨d.k₀, p⟩
    have f2 := analyticAt_pi_iff.1 (analyticAt_lift d pt hcov k l hyt (mem_atlas_source d pt hcov hyk))
      ⟨d.k₀, p⟩
    refine (f1.div f2 hp).congr ?_
    filter_upwards [hS.mem_nhds ⟨hyt, hyi, hyk⟩, f2.continuousAt.eventually_ne hp] with y' hy' hne
    exact (blockRatio_eq_div (sameOrbit_lift d pt hcov hy'.2.1 hy'.2.2) hne).symm
  ne_zero i k x hx := by
    obtain ⟨c, hc, hz⟩ := sameOrbit_lift d pt hcov hx.1 hx.2
    show blockRatio d.k₀ (d.R.lift (pt i) x) (d.R.lift (pt k) x) ≠ 0
    rw [hz, blockRatio_eq c ((lift_mem d pt hcov hx.2).1 d.k₀)]
    exact hc _
  cocycle i k l x hx := by
    obtain ⟨⟨hi, hk⟩, hl⟩ := hx
    obtain ⟨p, hp⟩ := (lift_mem d pt hcov hl).1 d.k₀
    have hkl := sameOrbit_lift d pt hcov hk hl
    have hkp : d.R.lift (pt k) x ⟨d.k₀, p⟩ ≠ 0 := by
      obtain ⟨c, hc, hz⟩ := hkl
      rw [hz]
      exact mul_ne_zero (hc _) hp
    show blockRatio d.k₀ (d.R.lift (pt i) x) (d.R.lift (pt l) x) =
      blockRatio d.k₀ (d.R.lift (pt i) x) (d.R.lift (pt k) x) * blockRatio d.k₀ (d.R.lift (pt k) x) (d.R.lift (pt l) x)
    rw [blockRatio_eq_div (sameOrbit_lift d pt hcov hi hl) hp,
      blockRatio_eq_div (sameOrbit_lift d pt hcov hi hk) hkp, blockRatio_eq_div hkl hp]
    field_simp
theorem contDiffAt_weight (A : HermLine ι) (hs : IsSmoothHerm A) (i l : Fin r) {y : Fin D → ℂ}
    (hy : y ∈ ((atlas d pt hcov).chart l).target) (hU : ((atlas d pt hcov).chart l).symm y ∈ d.R.U (pt i)) :
    ContDiffAt ℝ ∞ (fun y => 2 * Real.log (A.h (d.R.lift (pt i) (((atlas d pt hcov).chart l).symm y)))) y := by
  have hG := analyticAt_lift d pt hcov i l hy hU
  have hmem := d.R.mem (pt i) _ hU
  have hh : ContDiffAt ℝ ∞ A.h (d.R.lift (pt i) (((atlas d pt hcov).chart l).symm y)) :=
    hs.contDiffAt (isOpen_blockNonzero.mem_nhds hmem.1)
  have hu : ContDiffAt ℝ ∞ (fun z => 2 * Real.log (A.h z))
      (d.R.lift (pt i) (((atlas d pt hcov).chart l).symm y)) :=
    contDiffAt_const.mul (hh.log (A.pos _ hmem.1).ne')
  have := hu.comp y (hG.contDiffAt.restrict_scalars ℝ)
  exact this
def weight (A : HermLine ι) (hA : A.a = unitDeg d.k₀) (hs : IsSmoothHerm A) : Weight (bundle d pt hcov) where
  φ i x := 2 * Real.log (A.h (d.R.lift (pt i) x))
  smooth i l := fun y hy =>
    (contDiffAt_weight d pt hcov A hs i l hy.1 (mem_atlas_source d pt hcov hy.2)).contDiffWithinAt
  compat i k x hx := by
    obtain ⟨c, hc, hz⟩ := sameOrbit_lift d pt hcov hx.1 hx.2
    have hk := lift_mem d pt hcov hx.2
    simp only [bundle]
    rw [hz, blockRatio_eq c (hk.1 d.k₀), A.smul c _ hc, hA, prod_norm_unitDeg]
    have h1 : 0 < A.h (d.R.lift (pt k) x) := A.pos _ hk.1
    have h2 : 0 < ‖c d.k₀‖ := norm_pos_iff.2 (hc _)
    rw [Real.log_mul h2.ne' h1.ne', Real.log_pow]
    push_cast
    ring
def smoothVol : SmoothVolume (atlas d pt hcov) where
  μ := d.dV
  isProb := d.vol.1
  dens i := (d.vol.2 (chartIdx d.R.A (pt i))).choose
  smooth i := (d.vol.2 (chartIdx d.R.A (pt i))).choose_spec.1.mono fun _ hy => hy.1
  pos i y hy := (d.vol.2 (chartIdx d.R.A (pt i))).choose_spec.2.1 y hy.1
  chart_lintegral i g hg :=
    lintegral_chart (d.R.A.chart (chartIdx d.R.A (pt i))) d.dV _ (d.vol.2 _).choose_spec.1.continuousOn
      (d.vol.2 _).choose_spec.2.2 (d.R.isOpen_U (pt i)) g hg
def sec (b : MvPolynomial (Σ k, ι k) ℚ) : Fin (atlas d pt hcov).n → d.R.X → ℂ :=
  fun i => ((atlas d pt hcov).chart i).source.indicator
    fun x => eval (d.R.lift (pt i) x) (map (algebraMap ℚ ℂ) b)
end Datum
end BlockResolutionMetricPair
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


