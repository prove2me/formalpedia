-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actualGOUExitStoppingTimeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:43:46.179425+00:00
-- url     : https://prove2.me/submissions/56542625-add9-47e2-a390-0540715aa537

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : GOUInput Ω P) (y a : ℝ) :
    MeasureTheory.IsStoppingTime M.filtration (GOUExit M y a) ∧
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => GOUPath M y s w) (Ici t) t) := by
  let F := M.filtration
  haveI : F.IsRightContinuous :=
    Kyprianou.Ch03.completedNaturalLevyFiltrationRightContinuous P M.driver.X
      M.driver.levy F M.filtrationIsCompletedNatural
  have hNull (t : ℝ≥0) (A : Set Ω) (hA : P A = 0) : MeasurableSet[F t] A := by
    have hNat : Kyprianou.Ch03.IsCompletedNaturalFiltration P M.driver.X F :=
      M.filtrationIsCompletedNatural
    let N : Set (Set Ω) := {U | ∃ B : Set Ω, MeasurableSet B ∧ P B = 0 ∧ U ⊆ B}
    have hIncl : MeasurableSpace.generateFrom N ≤ F t := by
      rw [hNat t]
      exact le_sup_right
    apply hIncl A
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨toMeasurable P A,measurableSet_toMeasurable P A,
        (measure_toMeasurable A).trans hA,subset_toMeasurable P A⟩
  have hPast (s t : ℝ≥0) (hst : s ≤ t) : Measurable[F t] (GOUPath M y s) := by
    apply Measurable.mono _ (F.mono hst) le_rfl
    exact measurable_const.mul (measurable_const.add (M.integralAdapted s))
  have hr : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => GOUPath M y s w) (Ici t) t := by
    filter_upwards [M.integralCadlag] with w hw
    intro t
    have hE : Continuous (fun s : ℝ≥0 => Real.exp (-M.meanReversion*(s : ℝ))) := by fun_prop
    exact hE.continuousWithinAt.mul (continuousWithinAt_const.add (hw t).1)
  exact ⟨Kyprianou.Ch08.StageB.strictPassageStoppingTimeWithPastNullSetsV1 P F (GOUPath M y) a hPast hNull hr, hr⟩
