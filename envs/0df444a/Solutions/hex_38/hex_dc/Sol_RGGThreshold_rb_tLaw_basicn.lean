-- Prove2me | solution 1 for RGGThreshold.rb_tLaw_basicn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:14:00.033844+00:00
-- url     : https://prove2.me/submissions/1642c75b-a19e-4547-8693-16b337f99b90

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

namespace RBA_tlawn

lemma unifSphere_prob (d : ℕ) (hd : 1 ≤ d) : IsProbabilityMeasure (RGGDetect.unifSphere d) := by
  constructor
  unfold RGGDetect.unifSphere
  rw [Measure.smul_apply, smul_eq_mul]
  have h0 : volume.toSphere (Set.univ : Set (RGGDetect.Sph d)) ≠ 0 := by
    intro h
    rw [Measure.measure_univ_eq_zero, Measure.toSphere_eq_zero_iff_finrank] at h
    simp at h; omega
  exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)

lemma meas_firstCoord (k : ℕ) : Measurable (RGGThreshold.firstCoord (k := k)) := by
  unfold RGGThreshold.firstCoord
  by_cases h : 0 < k
  · simp only [h, dif_pos]
    exact (measurable_pi_apply _).comp
      ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_subtype_coe)
  · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const

lemma sphMarg_prob (m : ℕ) (hm : 1 ≤ m) : IsProbabilityMeasure (RGGThreshold.sphMarg m) := by
  haveI := unifSphere_prob m hm
  unfold RGGThreshold.sphMarg
  exact Measure.isProbabilityMeasure_map (meas_firstCoord m).aemeasurable

lemma meas_tW {n : ℕ} (i k : Fin n) :
    Measurable fun t : Fin n → Fin n → ℝ => RGGThreshold.tW t i k := by
  have hc : ∀ a b : Fin n, Measurable fun t : Fin n → Fin n → ℝ => t a b := fun a b =>
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  unfold RGGThreshold.tW
  split_ifs
  · refine (hc i k).mul (Finset.measurable_prod _ fun l _ => ?_)
    split_ifs
    · exact (measurable_const.sub ((hc i l).pow_const 2)).sqrt
    · exact measurable_const
  · refine Finset.measurable_prod _ fun l _ => ?_
    split_ifs
    · exact (measurable_const.sub ((hc i l).pow_const 2)).sqrt
    · exact measurable_const
  · exact measurable_const

lemma mset_imp {α : Type*} [MeasurableSpace α] (p : Prop) {s : Set α} (hs : MeasurableSet s) :
    MeasurableSet {x | p → x ∈ s} := by
  by_cases h : p <;> simp [h, hs]

lemma mset_forall {α ι : Type*} [MeasurableSpace α] [Countable ι] (P : ι → α → Prop)
    (h : ∀ i, MeasurableSet {x | P i x}) : MeasurableSet {x | ∀ i, P i x} := by
  have : {x | ∀ i, P i x} = ⋂ i, {x | P i x} := by ext x; simp
  rw [this]; exact MeasurableSet.iInter h

lemma mset_and {α : Type*} [MeasurableSpace α] (P Q : α → Prop)
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x ∧ Q x} := hP.inter hQ

end RBA_tlawn

open RBA_tlawn in
theorem solution (n d : ℕ) (hnd : n ≤ d) (τ : ℝ) :
    IsProbabilityMeasure (RGGThreshold.tLaw n d) ∧
    (∀ H : SimpleGraph (Fin n), MeasurableSet {t : Fin n → Fin n → ℝ | RGGThreshold.tGraph τ t = H}) ∧
    MeasurableSet (RGGThreshold.eventFn n d) := by
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ i k : Fin n, IsProbabilityMeasure (RGGThreshold.tComp n d i k) := by
      intro i k
      unfold RGGThreshold.tComp
      split_ifs with h
      · exact sphMarg_prob _ (by have := i.isLt; have : k.val < i.val := h; omega)
      · infer_instance
    unfold RGGThreshold.tLaw
    infer_instance
  · intro H
    have hip : ∀ i j : Fin n, Measurable fun t : Fin n → Fin n → ℝ =>
        ∑ k, RGGThreshold.tW t i k * RGGThreshold.tW t j k := fun i j =>
      Finset.measurable_sum _ fun k _ => (meas_tW i k).mul (meas_tW j k)
    have : {t : Fin n → Fin n → ℝ | RGGThreshold.tGraph τ t = H} =
        ⋂ i : Fin n, ⋂ j : Fin n, {t | (i ≠ j ∧ τ ≤ ∑ k, RGGThreshold.tW t i k *
          RGGThreshold.tW t j k) ↔ H.Adj i j} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h i j; rw [← h]; rfl
      · intro h; ext i j; exact h i j
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hA : H.Adj i j
    · simp only [hA, iff_true]
      exact (MeasurableSet.const _).inter (measurableSet_le measurable_const (hip i j))
    · simp only [hA, iff_false]
      exact ((MeasurableSet.const _).inter (measurableSet_le measurable_const (hip i j))).compl
  · have hipU : ∀ (s : ℕ) (i j : Fin n), Measurable fun t : Fin n → Fin n → ℝ =>
        RGGThreshold.ipUpTo s (RGGThreshold.tW t) i j := by
      intro s i j
      unfold RGGThreshold.ipUpTo
      refine Finset.measurable_sum _ fun k _ => ?_
      split_ifs
      · exact (meas_tW i k).mul (meas_tW j k)
      · exact measurable_const
    unfold RGGThreshold.eventFn RGGThreshold.truncW RGGThreshold.projWn
    refine mset_forall _ fun s => mset_imp _ (mset_imp _ ?_)
    refine mset_and _ _ ?_ (mset_and _ _ ?_ ?_)
    · refine mset_forall _ fun i => mset_forall _ fun j => mset_imp _ (mset_imp _ ?_)
      exact measurableSet_le (meas_tW i j).abs measurable_const
    · refine mset_forall _ fun i => mset_imp _ ?_
      exact measurableSet_le ((hipU s i i).sub measurable_const).abs measurable_const
    · refine mset_forall _ fun i => mset_forall _ fun j => mset_imp _ (mset_imp _ ?_)
      exact measurableSet_le (hipU s i j).abs measurable_const
