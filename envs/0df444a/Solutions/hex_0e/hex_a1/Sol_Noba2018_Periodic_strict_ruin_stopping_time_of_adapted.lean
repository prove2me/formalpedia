-- Prove2me | solution 1 for Noba2018.Periodic.strict_ruin_stopping_time_of_adapted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:45:05.338955+00:00
-- url     : https://prove2.me/submissions/3cc4d308-bb0c-41e1-b77a-f632fb70988d

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Adapted right-continuous reserves have a strict ruin stopping time in a
right-continuous filtration, even when the infimum is not itself negative. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous] (U : ℝ≥0 → Ω → ℝ)
    (hU : Adapted F U)
    (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t) :
    IsStoppingTime F (fun ω => ⨅ (t : ℝ≥0) (_ : U t ω < 0), (t : ℝ≥0∞)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro b
  let e : ℝ≥0∞ := (b : ℝ≥0∞)
  change MeasurableSet[F b] ((fun ω => ⨅ (t : ℝ≥0) (_ : U t ω < 0), (t : ℝ≥0∞)) ⁻¹' Iio e)
  have hq (ω : Ω) : (⨅ (t : ℝ≥0) (_ : U t ω < 0), (t : ℝ≥0∞)) < e ↔
      ∃ q : ℚ, (Real.toNNReal q : ℝ≥0∞) < e ∧ U (Real.toNNReal q) ω < 0 := by
    constructor
    · intro h
      obtain ⟨t,ht⟩ := iInf_lt_iff.1 h
      obtain ⟨htn,hte⟩ := iInf_lt_iff.1 ht
      have ha : ∀ᶠ s in 𝓝[Ici t] t, U s ω < 0 :=
        (hR ω t).eventually (Iio_mem_nhds htn)
      have hb : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ≥0∞) < e :=
        ENNReal.continuous_coe.continuousAt.eventually (Iio_mem_nhds hte)
      have he : ∀ᶠ s in 𝓝 t, s ∈ Ici t → (s : ℝ≥0∞) < e ∧ U s ω < 0 := by
        filter_upwards [eventually_nhdsWithin_iff.1 ha,hb] with s h₁ h₂ hs
        exact ⟨h₂,h₁ hs⟩
      obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.1 he
      obtain ⟨q,hqt,hqε⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) hε)
      have hq0 : 0 ≤ (q : ℝ) := t.2.trans hqt.le
      have hqco : ((Real.toNNReal q : ℝ≥0) : ℝ) = (q : ℝ) :=
        Real.coe_toNNReal _ hq0
      have hdist : dist (Real.toNNReal q) t < ε := by
        rw [NNReal.dist_eq,hqco,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
        linarith
      have hqt' : Real.toNNReal q ∈ Ici t := by
        change (t : ℝ) ≤ ((Real.toNNReal q : ℝ≥0) : ℝ)
        simpa [hqco] using hqt.le
      exact ⟨q,hδ hdist hqt'⟩
    · rintro ⟨q,hqe,hqu⟩
      exact ((iInf_le _ (Real.toNNReal q)).trans (iInf_le _ hqu)).trans_lt hqe
  have he :
      (fun ω => ⨅ (t : ℝ≥0) (_ : U t ω < 0), (t : ℝ≥0∞)) ⁻¹' Iio e =
      ⋃ q : ℚ, ({ω | (Real.toNNReal q : ℝ≥0∞) < e} ∩ {ω | U (Real.toNNReal q) ω < 0}) := by
    ext ω
    simpa only [mem_preimage,mem_Iio,mem_iUnion,mem_inter_iff,mem_setOf_eq] using hq ω
  rw [he]
  refine MeasurableSet.iUnion fun q => ?_
  by_cases h : (Real.toNNReal q : ℝ≥0∞) < e
  · have hb : Real.toNNReal q ≤ b := (ENNReal.coe_lt_coe.mp h).le
    simp only [h, setOf_true, univ_inter]
    exact measurableSet_lt (hU.measurable_le hb) measurable_const
  · simp [h]


