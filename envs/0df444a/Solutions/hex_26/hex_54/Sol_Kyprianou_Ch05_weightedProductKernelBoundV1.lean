-- Prove2me | solution 1 for Kyprianou.Ch05.weightedProductKernelBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:39:58.141659+00:00
-- url     : https://prove2.me/submissions/b031a938-16fd-455d-8276-9b340c2c61e0

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Bound a future-path kernel on the positive-weight stopped marks and integrate the resulting constant upper bound. -/
theorem solution
    {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (mu : Measure A) (nu : Measure B) [IsProbabilityMeasure nu]
    (W : A → ENNReal) (K : A × B → ENNReal) (c : ENNReal)
    (hW : Measurable W) (hK : Measurable K)
    (h : ∀ᵐ a ∂mu, W a ≠ 0 → (∫⁻ b, K (a,b) ∂nu) ≤ c) :
    (∫⁻ a, W a*(∫⁻ b, K (a,b) ∂nu) ∂mu) ≤
      (∫⁻ a, W a ∂mu)*c := by
  rw [← lintegral_mul_const _ hW]
  apply lintegral_mono_ae
  filter_upwards [h] with a ha
  by_cases hz : W a = 0
  · simp [hz]
  · exact mul_le_mul_right (ha hz) _
