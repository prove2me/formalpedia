-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.originalReserveAndGenuineLeftLimitMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:03:49.098294+00:00
-- url     : https://prove2.me/submissions/57e37be4-11bc-4c39-b24c-06c9757bee23

import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Theorems.hex_b6.hex_e9.Thm_adaptedGenuineLeftLimitStronglyPredictableV1

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal Classical Topology
set_option autoImplicit false

/-- The actual original reserve is jointly measurable, and its genuine
    left-limit reserve is predictable for the right-continuation filtration. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (X : SpectrallyNegativeLevy P F) :
    Measurable (fun p : ℝ≥0 × Ω => X.X p.1 p.2) ∧
      Measurable[F.rightCont.predictable]
        (fun p : ℝ≥0 × Ω => Function.leftLim (fun u => X.X u p.2) p.1) := by
  classical
  constructor
  · exact chat04_levy_joint_time_state_measurable X
  · let L : ℝ≥0 → Ω → ℝ := fun t w => Function.leftLim (fun s => X.X s w) t
    have hA : StronglyAdapted F.rightCont X.X :=
      fun t => (X.adapted t).stronglyMeasurable.mono (F.le_rightCont t)
    have h0 : StronglyMeasurable[F.rightCont 0] (L 0) := by
      have hZ : L 0 = (fun _ => (0 : ℝ)) := by
        funext w
        exact (leftLim_eq_of_isBot (f := fun s => X.X s w)
          (show IsBot (0 : ℝ≥0) from isBot_bot)).trans (X.X_zero w)
      rw [hZ]
      exact stronglyMeasurable_const
    have hLim (w : Ω) (t : ℝ≥0) (ht : 0 < t) :
        Tendsto (fun s => X.X s w) (𝓝[<] t) (𝓝 (L t w)) :=
      tendsto_leftLim_of_tendsto (X.leftLim w t ht)
    exact (adaptedGenuineLeftLimitStronglyPredictableV1 F.rightCont X.X L hA h0 hLim).measurable
