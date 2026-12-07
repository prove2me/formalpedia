-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.rational_bad_mark_cut_observer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:51:38.635487+00:00
-- url     : https://prove2.me/submissions/431f8a4a-0159-42a6-be95-1af6ed1adf1e

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution :
    let bad : Set (ℝ × ℝ) := {v | v.2 ≠ 0 ∨ v.1 < 0}
    let r (q : ℚ) : ℝ≥0 := Real.toNNReal q
    let read (p : ℝ≥0 → ℝ × ℝ) : ℝ≥0∞ :=
      ⨅ q : ℚ, if p (r q) ∈ bad then (r q : ℝ≥0∞) else ⊤
    Measurable read ∧
      (∀ p : ℝ≥0 → ℝ × ℝ,
        (∀ (t : ℝ≥0) (a : ℝ≥0∞), p t ∈ bad → (t : ℝ≥0∞) < a →
          ∃ q : ℚ, (r q : ℝ≥0∞) < a ∧ p (r q) ∈ bad) →
        read p = sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ p t.toNNReal ∈ bad}) ∧
      (∀ t : ℝ≥0,
        Measurable (fun p : ℝ≥0 → ℝ × ℝ =>
          if (t : ℝ≥0∞) < read p then p t else (0,1))) := by
  let bad : Set (ℝ × ℝ) := {v | v.2 ≠ 0 ∨ v.1 < 0}
  let r (q : ℚ) : ℝ≥0 := Real.toNNReal q
  let f (q : ℚ) (p : ℝ≥0 → ℝ × ℝ) : ℝ≥0∞ :=
    if p (r q) ∈ bad then (r q : ℝ≥0∞) else ⊤
  let read (p : ℝ≥0 → ℝ × ℝ) : ℝ≥0∞ := ⨅ q : ℚ, f q p
  have hb : MeasurableSet bad :=
    (measurable_snd (measurableSet_singleton 0)).compl.union
      (measurable_fst (measurableSet_Iio : MeasurableSet (Iio (0:ℝ))))
  have hF (q : ℚ) : Measurable (f q) :=
    measurable_const.piecewise ((measurable_pi_apply (r q) : Measurable (fun p : ℝ≥0 → ℝ × ℝ => p (r q))) hb) measurable_const
  have hRead : Measurable read := Measurable.iInf hF
  refine ⟨hRead,?_,?_⟩
  · intro p hNear
    let S := {t : ℝ≥0∞ | t ≠ ⊤ ∧ p t.toNNReal ∈ bad}
    change read p = sInf S
    refine le_antisymm (le_sInf ?_) (le_iInf fun q => ?_)
    · intro t ht
      by_contra! h
      obtain ⟨q,hq,hb⟩ := hNear t.toNNReal (read p) ht.2 (by rwa [ENNReal.coe_toNNReal ht.1])
      have H : read p ≤ f q p := iInf_le (fun q' => f q' p) q
      have hbad : p (r q) ∈ bad := hb
      exact hq.not_ge (H.trans_eq (if_pos hbad))
    · by_cases h : p (r q) ∈ bad
      · have ht : (r q : ℝ≥0∞) ∈ S := by simpa [S] using h
        simpa only [f,h,if_true] using sInf_le ht
      · simp [f,h]
  · intro t
    exact (measurable_pi_apply t).piecewise (measurableSet_lt measurable_const hRead) measurable_const
