-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.fixedReserveAndFutureIncrementPathProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:04:34.111571+00:00
-- url     : https://prove2.me/submissions/2b4e7180-e98d-45a5-9d9f-457377d8b168

import Theorems.hex_61.hex_93.Thm_AvramDividend_Classical_levy_strongMarkov_shiftedPath_indep_stoppedEvent
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- The reserve at a fixed time and the entire raw future-increment
    path have product law, with second marginal the original path law. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (X : SpectrallyNegativeLevy P F) (s : ℝ≥0) :
    Measure.map (fun w => (X.X s w, fun t : ℝ≥0 => X.X (s + t) w - X.X s w)) P =
      (Measure.map (X.X s) P).prod (Measure.map (fun w t => X.X t w) P) := by
  classical
  haveI := X.isProbability
  let U : Ω → ℝ := X.X s
  let V : Ω → (ℝ≥0 → ℝ) := fun w t => X.X (s + t) w - X.X s w
  let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X.X t w
  change P.map (fun w => (U w,V w)) = (P.map U).prod (P.map Y)
  have hXm (t : ℝ≥0) : Measurable (X.X t) := (X.adapted t).mono (F.le t) le_rfl
  have hU : Measurable U := hXm s
  have hV : Measurable V := measurable_pi_lambda _ fun t => (hXm (s+t)).sub (hXm s)
  have hY : Measurable Y := measurable_pi_lambda _ hXm
  haveI : IsProbabilityMeasure (P.map (fun w => (U w,V w))) :=
    Measure.isProbabilityMeasure_map (hU.prodMk hV).aemeasurable
  haveI : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU.aemeasurable
  haveI : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  apply Measure.ext_prod
  intro A B hA hB
  let E := U ⁻¹' A
  have hEm : MeasurableSet E := hA.preimage hU
  let I : Ω → ℝ := E.indicator (fun _ => 1)
  have hI : Measurable I := measurable_const.indicator hEm
  have hτ (t : ℝ≥0) : MeasurableSet[F t] {w : Ω | (fun _ : Ω => s) w ≤ t} := by
    by_cases ht : s ≤ t
    · simp [ht]
    · simp [ht]
  have hEf : MeasurableSet[F s] E := hA.preimage (X.adapted s)
  have hEA (t : ℝ≥0) : MeasurableSet[F t] (E ∩ {w : Ω | (fun _ : Ω => s) w ≤ t}) := by
    by_cases ht : s ≤ t
    · simpa [ht] using F.mono ht E hEf
    · simp [ht]
  have hv := levy_strongMarkov_shiftedPath_indep_stoppedEvent X (fun _ => s) hτ E hEA
  change P.map (fun w => (I w,V w)) = (P.map I).prod (P.map Y) at hv
  have heq := congrArg (fun (μ : Measure (ℝ × (ℝ≥0 → ℝ))) => μ ({1} ×ˢ B)) hv
  have hOne : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton 1
  have hIS : I ⁻¹' ({1} : Set ℝ) = E := by
    ext w
    by_cases hw : w ∈ E <;> simp [I, hw]
  rw [Measure.map_apply (hI.prodMk hV) (hOne.prod hB), Measure.prod_prod,
    Measure.map_apply hI hOne, hIS] at heq
  rw [Measure.map_apply (hU.prodMk hV) (hA.prod hB), Measure.prod_prod, Measure.map_apply hU hA]
  convert heq using 2
  ext w
  change (U w ∈ A ∧ V w ∈ B) ↔ (I w ∈ ({1} : Set ℝ) ∧ V w ∈ B)
  exact and_congr (show w ∈ I ⁻¹' ({1} : Set ℝ) ↔ w ∈ E by rw [hIS]).symm Iff.rfl
