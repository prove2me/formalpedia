-- Prove2me | solution 1 for Kyprianou.Ch06.gammaNonnegativeClockLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:06:22.633386+00:00
-- url     : https://prove2.me/submissions/36e2b5a4-a988-433d-84f0-f9247210e750

import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The gamma law is supported on nonnegative times, and clipping to NNReal
preserves every measurable integrand after coercion back to the reals. -/
theorem solution (a p : Real) (ha : 0 < a) (hp : 0 < p) :
    let G := gammaMeasure a p
    let Q := G.map Real.toNNReal
    IsProbabilityMeasure Q ∧
    ∀ f : Real → Complex, Measurable f →
      (∫ t, f (t : Real) ∂Q) = ∫ t, f t ∂G := by
  dsimp only
  let G := gammaMeasure a p
  let _ : IsProbabilityMeasure G := isProbabilityMeasure_gammaMeasure ha hp
  refine ⟨Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable, ?_⟩
  have hpos : ∀ᵐ t ∂G, 0 ≤ t := by
    rw [ae_iff]
    have he : {t : Real | ¬ 0 ≤ t} = Set.Iio 0 := by ext t; simp [not_le]
    rw [he]
    change gammaMeasure a p (Set.Iio 0) = 0
    rw [gammaMeasure, withDensity_apply _ (measurableSet_Iio : MeasurableSet (Set.Iio (0 : Real)))]
    rw [setLIntegral_congr_fun (g := fun _ => 0)
      (measurableSet_Iio : MeasurableSet (Set.Iio (0 : Real)))]
    · simp
    · intro t ht
      exact gammaPDF_of_neg ht
  intro f hf
  change (∫ t : NNReal, (f ∘ NNReal.toReal) t ∂G.map Real.toNNReal) = _
  rw [integral_map measurable_real_toNNReal.aemeasurable
    (hf.comp measurable_coe_nnreal_real).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hpos] with t ht
  simp [Real.coe_toNNReal t ht]
