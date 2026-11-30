-- Prove2me | solution 1 for Kyprianou.Ch05.levyCountableHitClockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:32:17.045483+00:00
-- url     : https://prove2.me/submissions/76f5362e-ae35-45b1-a8ec-40e489bf7264

import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_77.hex_d4.Thm_Kyprianou_Ch03_entranceAndHittingAreStoppingTimes
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The infimum of the positive singleton hitting clocks of a countable
family of levels is a stopping time in the completed natural filtration. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (y : ℕ → ℝ) :
    IsStoppingTime F (fun w => ⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {y n} w) := by
  letI : F.IsRightContinuous :=
    Kyprianou.Ch03.completedNaturalLevyFiltrationRightContinuous P X hX F hF
  apply IsStoppingTime.iInf
  intro n
  let e := Kyprianou.Ch03.firstEntranceTime X {y n}
  let t := Kyprianou.Ch03.firstHittingTime X {y n}
  have hc (v : WithTop ℝ≥0) (hv : v ≠ ⊤) : v = ((v.untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
    induction v using WithTop.recTopCoe with
    | top => exact (hv rfl).elim
    | coe u => rfl
  exact (Kyprianou.Ch03.entranceAndHittingAreStoppingTimes P F X hX hF
    {y n} (Or.inr isClosed_singleton) (fun w => (e w).untopD 0)
    (fun w => (t w).untopD 0) (fun w hw => hc (e w) (by simpa [e] using hw))
    (fun w hw => hc (t w) (by simpa [t] using hw))).2.1
