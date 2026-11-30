-- Prove2me | solution 1 for Kyprianou.Ch05.closedRandomNullSetSuperlevelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:33:42.685798+00:00
-- url     : https://prove2.me/submissions/ad0e49ba-2a1a-4329-b238-c30813f7eaff

import Mathlib
import Theorems.hex_52.hex_cf.Thm_Kyprianou_Ch05_closedRandomSetProbabilityLimitV1
import Theorems.hex_d8.hex_a6.Thm_Kyprianou_Ch05_aeProbabilityZeroOfAeSpatialZeroV1
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set (Ω × ℝ)) (hm : MeasurableSet A)
    (hc : ∀ ω, IsClosed (Prod.mk ω ⁻¹' A))
    (hn : ∀ᵐ ω ∂P, volume (Prod.mk ω ⁻¹' A) = 0)
    (a : ℝ≥0∞) (ha : 0 < a) :
    IsClosed {z : ℝ | a ≤ P ((fun ω => (ω, z)) ⁻¹' A)} ∧
      volume {z : ℝ | a ≤ P ((fun ω => (ω, z)) ⁻¹' A)} = 0 := by
  let C (ω : Ω) := Prod.mk ω ⁻¹' A
  have hmeas (z : ℝ) : MeasurableSet {ω | z ∈ C ω} :=
    hm.preimage (measurable_id.prodMk measurable_const)
  constructor
  · apply IsSeqClosed.isClosed
    intro x z hx hlim
    exact Kyprianou.Ch05.closedRandomSetProbabilityLimitV1 P C hc
      hmeas x z hlim a hx
  · have hz := Kyprianou.Ch05.aeProbabilityZeroOfAeSpatialZeroV1 P A hm hn
      (measurable_measure_prodMk_right hm)
    apply measure_mono_null (t := {z : ℝ | ¬ P ((fun ω => (ω, z)) ⁻¹' A) = 0})
    · intro z hz' he
      exact ha.not_ge (he ▸ hz')
    · exact ae_iff.mp hz

