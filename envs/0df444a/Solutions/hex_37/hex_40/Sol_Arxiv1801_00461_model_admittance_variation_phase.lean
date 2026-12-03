-- Prove2me | solution 1 for Arxiv1801_00461.model_admittance_variation_phase
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:34:28.293333+00:00
-- url     : https://prove2.me/submissions/80fd11d0-7386-408d-a504-4de3c43f628b

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic
import Theorems.hex_39.hex_c9.Thm_Arxiv1801_00461_model_apparent_conductivity_deviation

open MeasureTheory Filter Topology Arxiv1801_00461

private lemma pvRegion_measurable (ω δ : ℝ) : MeasurableSet (pvRegion ω δ) := by
  unfold pvRegion
  have h1 : MeasurableSet {a : ℝ | δ < |a - ω|} :=
    measurableSet_lt measurable_const (measurable_id.sub measurable_const).abs
  have h2 : MeasurableSet {a : ℝ | δ < |a|} :=
    measurableSet_lt measurable_const measurable_id.abs
  have h3 : MeasurableSet {a : ℝ | |a| < 1 / δ} :=
    measurableSet_lt measurable_id.abs measurable_const
  exact h1.inter (h2.inter h3)

private lemma mem_pvRegion_neg {ω δ a : ℝ} :
    a ∈ pvRegion (-ω) δ ↔ -a ∈ pvRegion ω δ := by
  simp only [pvRegion, Set.mem_ofPred_eq, sub_neg_eq_add, abs_neg]
  have h : |-a - ω| = |a + ω| := by
    rw [show -a - ω = -(a + ω) by ring, abs_neg]
  rw [h]

private lemma hasHilbert_neg_of_odd {f : ℝ → ℝ} (hodd : ∀ a, f (-a) = -f a) {ω v : ℝ}
    (h : HasHilbert f ω v) : HasHilbert f (-ω) v := by
  have heq_ind : ∀ δ a, (pvRegion (-ω) δ).indicator (fun x => f x / (x - -ω)) a =
      (pvRegion ω δ).indicator (fun x => f x / (x - ω)) (-a) := by
    intro δ a
    by_cases ha : a ∈ pvRegion (-ω) δ
    · have hna : -a ∈ pvRegion ω δ := mem_pvRegion_neg.mp ha
      rw [Set.indicator_of_mem ha, Set.indicator_of_mem hna, hodd a]
      have hden : -a - ω = -(a - -ω) := by ring
      rw [hden, div_eq_mul_inv, div_eq_mul_inv, inv_neg]
      ring
    · have hna : -a ∉ pvRegion ω δ := fun h' => ha (mem_pvRegion_neg.mpr h')
      rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hna]
  constructor
  · filter_upwards [h.1] with δ hδ
    rw [← integrable_indicator_iff (pvRegion_measurable (-ω) δ)]
    have hcomp : Integrable (fun a => (pvRegion ω δ).indicator (fun x => f x / (x - ω)) (-a)) :=
      ((integrable_indicator_iff (pvRegion_measurable ω δ)).mpr hδ).comp_neg
    refine hcomp.congr (Filter.Eventually.of_forall fun a => (heq_ind δ a).symm)
  · refine h.2.congr' (Filter.Eventually.of_forall fun δ => ?_)
    unfold hilbertTrunc
    congr 1
    rw [← integral_indicator (pvRegion_measurable ω δ),
      ← integral_indicator (pvRegion_measurable (-ω) δ)]
    have hmp : MeasurePreserving (fun a : ℝ => -a) (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg volume
    have hcomp := hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun a => (pvRegion ω δ).indicator (fun x => f x / (x - ω)) a)
    rw [← hcomp]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => (heq_ind δ a).symm)

private lemma omegaEpsDev_odd (eps0 kappa x a : ℝ) :
    omegaEpsDev eps0 kappa x (-a) = -omegaEpsDev eps0 kappa x a := by
  unfold omegaEpsDev epsModel
  rw [abs_neg]
  ring

private lemma omegaEpsDev_of_pos (eps0 kappa x ω : ℝ) (hω : 0 < ω) :
    omegaEpsDev eps0 kappa x ω = kappa / ω ^ (1 + x) := by
  unfold omegaEpsDev epsModel
  rw [add_sub_cancel_left, abs_of_pos hω]
  have hpow : ω ^ (2 + x) = ω * ω ^ (1 + x) := by
    rw [show (2 : ℝ) + x = 1 + (1 + x) by ring, Real.rpow_add hω, Real.rpow_one]
  rw [hpow]
  have hω0 : ω ≠ 0 := hω.ne'
  have hωx : ω ^ (1 + x) ≠ 0 := (Real.rpow_pos_of_pos hω (1 + x)).ne'
  field_simp

theorem solution (eps0 kappa x : ℝ) (heps0 : 0 < eps0)
    (hkappa : 0 < kappa) (hx1 : -1 < x) (hx2 : x < 1) (hk1 : kappaOne kappa x ≠ 0) :
    (∀ ω : ℝ, ω ≠ 0 → ∃ v : ℝ, HasHilbert (omegaEpsDev eps0 kappa x) ω v) ∧
    (∀ ω : ℝ, 0 < ω → omegaEpsDev eps0 kappa x ω / appCondDevModel eps0 kappa x ω =
        -kappa / kappaOne kappa x) ∧
    (∀ ω : ℝ, ω < 0 → omegaEpsDev eps0 kappa x ω / appCondDevModel eps0 kappa x ω =
        kappa / kappaOne kappa x) := by
  have hm12 := (model_apparent_conductivity_deviation eps0 kappa x heps0 hkappa.le hx1 hx2).2
  refine ⟨?_, ?_, ?_⟩
  · intro ω hω
    rcases lt_or_gt_of_ne hω with hneg | hpos
    · have hpos' : 0 < -ω := neg_pos.mpr hneg
      have h := hasHilbert_neg_of_odd (omegaEpsDev_odd eps0 kappa x) (hm12 (-ω) hpos')
      rw [neg_neg] at h
      exact ⟨_, h⟩
    · exact ⟨_, hm12 ω hpos⟩
  · intro ω hω
    have hH := hm12 ω hω
    have hcond : appCondDevModel eps0 kappa x ω = -(kappaOne kappa x / ω ^ (1 + x)) := by
      unfold appCondDevModel hilbert
      rw [hH.2.limUnder_eq]
    rw [hcond, omegaEpsDev_of_pos eps0 kappa x ω hω]
    have hpow : ω ^ (1 + x) ≠ 0 := (Real.rpow_pos_of_pos hω (1 + x)).ne'
    field_simp
  · intro ω hω
    have hpos : 0 < -ω := neg_pos.mpr hω
    have hH := hasHilbert_neg_of_odd (omegaEpsDev_odd eps0 kappa x) (hm12 (-ω) hpos)
    rw [neg_neg] at hH
    have hcond : appCondDevModel eps0 kappa x ω = -(kappaOne kappa x / (-ω) ^ (1 + x)) := by
      unfold appCondDevModel hilbert
      rw [hH.2.limUnder_eq]
    have hdev : omegaEpsDev eps0 kappa x ω = -(kappa / (-ω) ^ (1 + x)) := by
      have := omegaEpsDev_odd eps0 kappa x (-ω)
      rw [neg_neg] at this
      rw [this, omegaEpsDev_of_pos eps0 kappa x (-ω) hpos]
    rw [hcond, hdev]
    have hpow : (-ω) ^ (1 + x) ≠ 0 := (Real.rpow_pos_of_pos hpos (1 + x)).ne'
    field_simp
