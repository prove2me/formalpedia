-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strictPassageStoppingTimeWithPastNullSetsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:37:20.020642+00:00
-- url     : https://prove2.me/submissions/06ba2794-b77f-4fe0-848f-6a66dbd8916c

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 m) [F.IsRightContinuous]
    (X : ℝ≥0 → Ω → ℝ) (a : ℝ)
    (hPast : ∀ s t, s ≤ t → Measurable[F t] (X s))
    (hNull : ∀ t A, P A = 0 → MeasurableSet[F t] A)
    (hRight : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    MeasureTheory.IsStoppingTime F (tauPlus X a) := by
  classical
  obtain ⟨S, hSC, hSD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable S := hSC.to_subtype
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let J := {s : S // 0 < s.1 ∧ s.1 < t}
  let A : Set Ω := {ω | tauPlus X a ω < (t : WithTop ℝ≥0)}
  let B : Set Ω := ⋃ s : J, {ω | a < X s.1.1 ω}
  have hB : MeasurableSet[F t] B :=
    MeasurableSet.iUnion fun s => measurableSet_lt measurable_const (hPast _ _ s.2.2.le)
  have hEq : A =ᵐ[P] B := by
    filter_upwards [hRight] with ω hω
    apply propext
    change tauPlus X a ω < (t : WithTop ℝ≥0) ↔ ω ∈ B
    unfold tauPlus
    rw [sInf_lt_iff]
    constructor
    · rintro ⟨_, ⟨u, h0, rfl, hx⟩, hut₀⟩
      have hut : u < t := WithTop.coe_lt_coe.mp hut₀
      have hn : {s | a < X s ω} ∈ 𝓝[>] u :=
        ((hω u).mono Ioi_subset_Ici_self).tendsto (Ioi_mem_nhds hx)
      obtain ⟨d, hd, hd'⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hut).1 hn
      obtain ⟨v, hvS, hvI⟩ := hSD.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hd.1)
      exact mem_iUnion.mpr ⟨⟨⟨v, hvS⟩, h0.trans hvI.1, hvI.2.trans_le hd.2⟩, hd' hvI⟩
    · intro hw
      obtain ⟨s, hs⟩ := mem_iUnion.mp hw
      exact ⟨(s.1.1 : WithTop ℝ≥0), ⟨s.1.1, s.2.1, rfl, hs⟩, WithTop.coe_lt_coe.mpr s.2.2⟩
  have hN := hNull t (symmDiff B A) (measure_symmDiff_eq_zero_iff.mpr hEq.symm)
  simpa only [symmDiff_symmDiff_cancel_left] using hB.symmDiff hN
