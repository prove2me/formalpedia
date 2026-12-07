-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.rational_path_passage_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:23:01.725081+00:00
-- url     : https://prove2.me/submissions/bbef82c9-9e65-4a37-9d73-7de41f4d0c85

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution :
    let R := fun (z : ℝ) (f : Time → ℝ) =>
      sInf ((fun q : ℚ => (Real.toNNReal (q : ℝ) : Mass)) ''
        {q : ℚ | z < f (Real.toNNReal (q : ℝ))})
    Measurable (fun p : ℝ × (Time → ℝ) => R p.1 p.2) ∧
    ∀ (z : ℝ) (f : Time → ℝ),
      f 0 ≤ z → (∀ t : Time, ContinuousWithinAt f (Ici t) t) →
      R z f = (show Mass from Kyprianou.Ch03.firstHittingTime (fun t (_ : Unit) => f t) (Ioi z) ()) := by
  let R := fun (z : ℝ) (f : Time → ℝ) =>
    sInf ((fun q : ℚ => (Real.toNNReal (q : ℝ) : Mass)) ''
      {q : ℚ | z < f (Real.toNNReal (q : ℝ))})
  refine ⟨?_,?_⟩
  · apply measurable_of_Iio
    intro b
    have hEq : (fun p : ℝ × (Time → ℝ) => R p.1 p.2) ⁻¹' Iio b =
        ⋃ q : ℚ, {p | p.1 < p.2 (Real.toNNReal (q : ℝ)) ∧ (Real.toNNReal (q : ℝ) : Mass) < b} := by
      ext p
      change R p.1 p.2 < b ↔ _
      dsimp only [R]
      rw [sInf_lt_iff]
      constructor
      · rintro ⟨_,⟨q,hq,rfl⟩,hl⟩
        exact mem_iUnion.mpr ⟨q,hq,hl⟩
      · intro hp
        obtain ⟨q,hq,hl⟩ := mem_iUnion.mp hp
        exact ⟨_,⟨q,hq,rfl⟩,hl⟩
    rw [hEq]
    apply MeasurableSet.iUnion
    intro q
    have hm : MeasurableSet {p : ℝ × (Time → ℝ) | p.1 < p.2 (Real.toNNReal (q : ℝ))} :=
      measurableSet_lt measurable_fst ((measurable_pi_apply (Real.toNNReal (q : ℝ))).comp measurable_snd)
    by_cases hn : (Real.toNNReal (q : ℝ) : Mass) < b
    · simpa only [hn,and_true] using hm
    · simp [hn]
  · intro z f hf0 hf
    let S := (fun t : Time => (t : Mass)) '' {t : Time | 0 < t ∧ z < f t}
    let Q := (fun q : ℚ => (Real.toNNReal (q : ℝ) : Mass)) ''
        {q : ℚ | z < f (Real.toNNReal (q : ℝ))}
    change sInf Q = sInf S
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨t,⟨ht,hzt⟩,rfl⟩
      by_contra! ht'
      have hAbove : ∀ᶠ r : Time in nhdsWithin t (Ici t), (r : Mass) < sInf Q :=
        nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds ht'))
      have hHigh := (hf t).eventually (lt_mem_nhds hzt)
      obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp (hAbove.and hHigh)
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + ε by linarith)
      let r := Real.toNNReal (q : ℝ)
      have hr : (r : ℝ) = q := Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)
      have hrt : t ≤ r := by rw [← NNReal.coe_le_coe,hr]; exact hq.le
      have hd : r ∈ Metric.ball t ε := by
        rw [Metric.mem_ball,NNReal.dist_eq,hr,abs_of_nonneg (sub_nonneg.mpr hq.le)]
        linarith
      obtain ⟨hqr,hfz⟩ := hball ⟨hd,hrt⟩
      exact hqr.not_ge (sInf_le (show (r : Mass) ∈ Q from ⟨q,hfz,rfl⟩))
    · apply sInf_le_sInf
      rintro _ ⟨q,hq,rfl⟩
      refine ⟨_,⟨?_,hq⟩,rfl⟩
      by_contra! hn
      have he : Real.toNNReal (q : ℝ) = 0 := le_antisymm hn zero_le
      change z < f (Real.toNNReal (q : ℝ)) at hq
      rw [he] at hq
      exact hq.not_ge hf0
