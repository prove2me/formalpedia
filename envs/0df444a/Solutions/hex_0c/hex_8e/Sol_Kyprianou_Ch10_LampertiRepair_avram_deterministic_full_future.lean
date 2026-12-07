-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.avram_deterministic_full_future
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:47:53.434494+00:00
-- url     : https://prove2.me/submissions/f3c9fcde-2e2e-4877-a909-3d48534e98c1

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_78.hex_48.Thm_Kyprianou_Ch10_LampertiRepair_full_past_independence_from_indicator_tests
import Theorems.hex_61.hex_93.Thm_AvramDividend_Classical_levy_strongMarkov_shiftedPath_indep_stoppedEvent
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {D : Type*} [mD : MeasurableSpace D] (P : Measure D)
    {F : Filtration ℝ≥0 mD} (X : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (a : ℝ≥0) :
    IndepFun (fun w t => X.X (min t a) w)
      (fun w t => X.X (a+t) w - X.X a w) P ∧
    P.map (fun w t => X.X (a+t) w - X.X a w) = P.map (fun w t => X.X t w) := by
  letI : IsProbabilityMeasure P := X.isProbability
  let past (w : D) (t : ℝ≥0) := X.X (min t a) w
  let inc (w : D) (t : ℝ≥0) := X.X (a+t) w-X.X a w
  let R := P.map (fun w t => X.X t w)
  have hc (t : ℝ≥0) : Measurable (X.X t) := (X.adapted t).mono (F.le t) le_rfl
  have hPastCoord (t : ℝ≥0) : @Measurable D ℝ (F a) inferInstance (fun w => past w t) :=
    X.adapted.measurable_le (min_le_right _ _)
  have hp : @Measurable D (ℝ≥0 → ℝ) (F a) inferInstance past := by
    letI : MeasurableSpace D := F a
    exact measurable_pi_lambda past hPastCoord
  letI : IsProbabilityMeasure R := Measure.isProbabilityMeasure_map (measurable_pi_lambda _ hc).aemeasurable
  have hi : Measurable inc := measurable_pi_lambda _ (fun t => (hc (a+t)).sub (hc a))
  have hτ (s : ℝ≥0) : MeasurableSet[F s] {w : D | (fun _ : D => a) w ≤ s} := by
    by_cases h : a ≤ s <;> simp [h]
  apply Kyprianou.Ch10.LampertiRepair.full_past_independence_from_indicator_tests P R past inc (hp.mono (F.le a) le_rfl) hi
  intro A hA
  have hA' : MeasurableSet[F a] A := by
    rcases hA with rfl | ⟨B,hB,rfl⟩
    · exact MeasurableSet.univ
    · exact hp hB
  have hStop (s : ℝ≥0) : MeasurableSet[F s] (A ∩ {w : D | (fun _ : D => a) w ≤ s}) := by
    by_cases hs : a ≤ s
    · simpa [hs] using (F.mono hs _ hA')
    · simp [hs]
  exact levy_strongMarkov_shiftedPath_indep_stoppedEvent X (fun _ : D => a) hτ A hStop
