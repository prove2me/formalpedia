-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.avramBarrierJointPayoff_eq_reflectedSupJointPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T10:50:33.594301+00:00
-- url     : https://prove2.me/submissions/fd179cf1-2e89-4f54-9b8c-1ee75a9eb8a3

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_75.hex_e2.Thm_Kyprianou_Ch08_StageB_avramBarrierReserveAndRuin_eq_reflectedSupExit

open MeasureTheory Set
open scoped NNReal ENNReal

open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- Transform the exact Chapter 8 joint terminal payoff into the stopped Avram
    controlled-surplus exponential payoff. No moment or optional stopping assumption
    is used in this pathwise identity. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ}
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (q θ x a : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) (ω : Ω) :
    reflectedSupJointPayoff A.X q θ x a ω =
      Real.exp (-θ * a) *
        (match (AvramDividend.Classical.ruinTime A (a - x)
            (AvramDividend.Classical.barrierStrategy A (a - x) a) ω : WithTop ℝ≥0) with
        | ⊤ => 0
        | (t : ℝ≥0) =>
            Real.exp (-q * (t : ℝ) + θ * AvramDividend.Classical.riskProcess A (a - x)
              (AvramDividend.Classical.barrierStrategy A (a - x) a) t ω)) := by
  obtain ⟨hreserve, htime⟩ := avramBarrierReserveAndRuin_eq_reflectedSupExit A x a hx hxa ω
  rw [htime]
  unfold reflectedSupJointPayoff
  cases reflectedSupExit A.X x a ω using WithTop.recTopCoe with
  | top => simp
  | coe t =>
    change Real.exp (-q * (t : ℝ) - θ * reflectAtSup A.X x t ω) =
      Real.exp (-θ * a) * Real.exp (-q * (t : ℝ) + θ *
        AvramDividend.Classical.riskProcess A (a - x)
          (AvramDividend.Classical.barrierStrategy A (a - x) a) t ω)
    rw [hreserve t, ← Real.exp_add]
    congr 1
    ring


