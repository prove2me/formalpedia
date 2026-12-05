-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.finiteSumSpectrallyNegativeBVLevyMeasuresV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:17:36.219887+00:00
-- url     : https://prove2.me/submissions/49715755-c09a-42e8-8824-00fd9eb73ed3

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped ENNReal BigOperators
set_option autoImplicit false

theorem solution (n : ℕ) (T : Fin n → LevyKhintchineTriple)
    (hneg : ∀ i, (T i).levyMeasure (Ici (0 : ℝ)) = 0)
    (hBV : ∀ i, HasBoundedVariationTriplet ((T i).gaussianVariance : ℝ) (T i).levyMeasure) :
    let ν := ∑ i : Fin n, (T i).levyMeasure
    IsLevyMeasure ν ∧ ν (Ici (0 : ℝ)) = 0 ∧
      HasBoundedVariationTriplet (∑ i : Fin n, ((T i).gaussianVariance : ℝ)) ν := by
  dsimp only
  let M : Fin n → Measure ℝ := fun i => (T i).levyMeasure
  have hsmall : (∫⁻ x in Ioo (-1 : ℝ) 0, ENNReal.ofReal |x| ∂(∑ i, M i)) < ⊤ := by
    rw [← lintegral_indicator measurableSet_Ioo, lintegral_finsetSum_measure]
    exact ENNReal.sum_lt_top.mpr (fun i _ => by
      rw [lintegral_indicator measurableSet_Ioo]
      exact (hBV i).2)
  have hL : IsLevyMeasure (∑ i, M i) := by
    refine ⟨?_,?_⟩
    · rw [Measure.finsetSum_apply]
      simp_rw [show ∀ i, (M i) {0} = 0 from fun i => (T i).levyMeasure_isLevyMeasure.1]
      simp
    · rw [lintegral_finsetSum_measure]
      exact ENNReal.sum_lt_top.mpr (fun i _ => (T i).levyMeasure_isLevyMeasure.2)
  refine ⟨hL, ?_, ?_⟩
  · change (∑ i, M i) (Ici (0 : ℝ)) = 0
    rw [Measure.finsetSum_apply]
    simp_rw [show ∀ i, M i (Ici (0 : ℝ)) = 0 from hneg]
    simp
  · refine ⟨?_, hsmall⟩
    simp_rw [fun i => (hBV i).1, Finset.sum_const_zero]
