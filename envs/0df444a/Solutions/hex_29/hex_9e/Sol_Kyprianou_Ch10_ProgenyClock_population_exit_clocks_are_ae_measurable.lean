-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.population_exit_clocks_are_ae_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:49:03.963486+00:00
-- url     : https://prove2.me/submissions/ccb282de-42dc-47f7-b41b-5130d29ec39b

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction upcross)
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hR : HasCadlagPaths Y) (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y)
    (x a : Time) :
    AEMeasurable (upcross Y a) (Y.law x) ∧ AEMeasurable (extinction Y) (Y.law x) := by
  let R (q : ℚ) := Real.toNNReal (q : ℝ)
  let F (O : Set Mass) (w : Ω) : Mass :=
    sInf ((fun q : ℚ => (R q : Mass)) '' {q | 0 < R q ∧ Y.process (R q) w ∈ O})
  have hF (O : Set Mass) (hO : MeasurableSet O) : Measurable (F O) := by
    apply measurable_of_Iio
    intro b
    have H : F O ⁻¹' Iio b =
      ⋃ q : ℚ, if 0 < R q ∧ (R q : Mass) < b
        then Y.process (R q) ⁻¹' O else ∅ := by
      ext w
      change F O w < b ↔ _
      rw [sInf_lt_iff]
      constructor
      · rintro ⟨_,⟨q,hq,rfl⟩,hb⟩
        have htest : 0 < R q ∧ (R q : Mass) < b := ⟨hq.1,hb⟩
        exact mem_iUnion.mpr ⟨q,by simpa only [if_pos htest,mem_preimage] using hq.2⟩
      · intro hw
        obtain ⟨q,hq⟩ := mem_iUnion.mp hw
        by_cases h : 0 < R q ∧ (R q : Mass) < b
        · exact ⟨_,⟨q,⟨h.1,by simpa only [if_pos h,mem_preimage] using hq⟩,rfl⟩,h.2⟩
        · simp [h] at hq
    rw [H]
    apply MeasurableSet.iUnion
    intro q
    split
    · exact Y.measurable_coordinate _ hO
    · exact MeasurableSet.empty
  have H (O : Set Mass) (w : Ω)
      (hMove : ∀ s : Time, 0 < s → Y.process s w ∈ O →
        ∀ᶠ t : Time in nhdsWithin s (Ici s), Y.process t w ∈ O) :
      sInf {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ Y.process t.toNNReal w ∈ O} = F O w := by
    let B : Set Mass := {t | t ≠ ⊤ ∧ 0 < t ∧ Y.process t.toNNReal w ∈ O}
    change sInf B = F O w
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨q,hq,rfl⟩
      exact sInf_le (show (R q : Mass) ∈ B from
        ⟨ENNReal.coe_ne_top,ENNReal.coe_pos.mpr hq.1,by simpa only [ENNReal.toNNReal_coe] using hq.2⟩)
    · apply le_sInf
      intro b hb
      by_contra! hContra
      let s := b.toNNReal
      have hbs : (s : Mass) = b := ENNReal.coe_toNNReal hb.1
      have hs : 0 < s := ENNReal.coe_pos.mp (hbs.symm ▸ hb.2.1)
      have ht : ∀ᶠ t : Time in nhdsWithin s (Ici s), (t : Mass) < F O w :=
        nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually
          (gt_mem_nhds (hbs.symm ▸ hContra)))
      obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp ((hMove s hs hb.2.2).and ht)
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (s : ℝ) < (s : ℝ)+ε by linarith)
      have hr : (R q : ℝ) = q := Real.coe_toNNReal _ (s.coe_nonneg.trans hq.le)
      have hsr : s < R q := NNReal.coe_lt_coe.mp (hr.symm ▸ hq)
      have hd : R q ∈ Metric.ball s ε := by
        rw [Metric.mem_ball,NNReal.dist_eq,hr,abs_of_nonneg (sub_nonneg.mpr hq.le)]
        linarith
      obtain ⟨hqO,hqF⟩ := hball (show R q ∈ Metric.ball s ε ∩ Ici s from ⟨hd,hsr.le⟩)
      exact hqF.not_ge (sInf_le (show (R q : Mass) ∈ _ from ⟨q,⟨hs.trans hsr,hqO⟩,rfl⟩))
  constructor
  · refine ⟨F (Ioi (a : Mass)),hF _ measurableSet_Ioi,?_⟩
    filter_upwards [hR x] with w hw
    exact H _ w (fun s _ hs => (hw.1 s).eventually (lt_mem_nhds hs))
  · refine ⟨F ({0} : Set Mass),hF _ (measurableSet_singleton 0),?_⟩
    filter_upwards [hAbs x] with w hw
    exact H ({0} : Set Mass) w
      (fun s _ hs => (show ∀ᶠ t : Time in nhdsWithin s (Ici s), t ∈ Ici s from self_mem_nhdsWithin).mono
        fun t ht => mem_singleton_iff.mpr ((hw s t ht).1 (mem_singleton_iff.mp hs)))

