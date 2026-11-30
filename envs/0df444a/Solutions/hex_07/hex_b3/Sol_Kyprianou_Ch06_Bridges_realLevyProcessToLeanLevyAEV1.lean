-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:27:26.020056+00:00
-- url     : https://prove2.me/submissions/b7405110-0e6d-4524-ba52-20265c123dbe

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_ec.hex_ed.Thm_Kyprianou_Ch06_weakGridIndependentIncrements
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The Chapter 6 Lévy process admits a common a.s.-equal version satisfying the Chapter 3 predicate. -/
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    ∃ Y : NNReal → Omega → Real, ProbabilityTheory.IsLevyProcess Y P ∧
      (∀ t, Measurable (Y t)) ∧ (∀ᵐ w ∂P, ∀ t, Y t w = X t w) := by
  classical
  obtain ⟨hm, hz, hs, hi, hc⟩ := hX
  let Y : NNReal → Omega → Real := fun t w => X t w - X 0 w
  have hY : ∀ t, Measurable (Y t) := fun t => (hm t).sub (hm 0)
  have hdiff (s t : NNReal) (w : Omega) :
      Y t w - Y s w = X t w - X s w := by
    dsimp [Y]
    ring
  have heq : ∀ᵐ w ∂P, ∀ t, Y t w = X t w := by
    filter_upwards [hz] with w hw
    intro t
    simp [Y, hw]
  refine ⟨Y, ⟨?_, ?_, ?_, ?_⟩, hY, heq⟩
  · funext w
    simp [Y]
  · apply Kyprianou.Ch06.weakGridIndependentIncrements P Y (measure_univ)
    intro n times ht A hA
    simp only [hdiff]
    exact hi n times ht A hA
  · intro s t
    refine ⟨?_, ?_, ?_⟩
    · exact ((hY (s+t)).sub (hY s)).aemeasurable
    · exact ((hY t).sub (hY 0)).aemeasurable
    · change Measure.map (fun w => Y (s+t) w - Y s w) P =
        Measure.map (fun w => Y t w - Y 0 w) P
      simp only [hdiff]
      rw [hs]
      apply Measure.map_congr
      filter_upwards [hz] with w hw
      simp [hw]
  · filter_upwards [hc] with w hw
    intro t
    obtain ⟨hr, hl⟩ := hw t
    refine ⟨hr.sub continuousWithinAt_const, ?_⟩
    rcases hl with ht | ⟨l, hl⟩
    · subst t
      exact ⟨0, by simp⟩
    · exact ⟨l - X 0 w, hl.sub tendsto_const_nhds⟩
