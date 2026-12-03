-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P89.pettisExpectation_exists
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:01:10.493972+00:00
-- url     : https://prove2.me/submissions/17bcfec3-24e1-43ca-a574-e23a90707fc1

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
open scoped ENNReal

universe u v

theorem solution {Omega : Type u} [MeasurableSpace Omega]
    {B : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] [TopologicalSpace.SeparableSpace B]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Omega → B) (hX : @Measurable Omega B _ (borel B) X)
    (hfinite : (∫⁻ o, ENNReal.ofReal ‖X o‖ ∂P) < ∞) :
    ∃ b : B, ∀ l : B →L[ℝ] ℝ, Integrable (fun o => l (X o)) P ∧
      l b = ∫ o, l (X o) ∂P := by
  letI : MeasurableSpace B := borel B
  letI : BorelSpace B := ⟨rfl⟩
  have hInt : Integrable X P :=
    ⟨hX.aestronglyMeasurable, (hasFiniteIntegral_iff_norm X).mpr hfinite⟩
  refine ⟨∫ o, X o ∂P, ?_⟩
  intro l
  exact ⟨l.integrable_comp hInt, (l.integral_comp_comm hInt).symm⟩
