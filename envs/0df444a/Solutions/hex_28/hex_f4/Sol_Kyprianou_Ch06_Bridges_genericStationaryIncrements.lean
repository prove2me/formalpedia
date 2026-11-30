-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.genericStationaryIncrements
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:54:11.152643+00:00
-- url     : https://prove2.me/submissions/e1088c84-281f-4628-b5b2-72a5b6a58512

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic
import Definitions.hex_ea.hex_eb.Def_LeanLevy_Processes_StochasticProcess

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Chapter 6 real Lévy-process stationary increment law, transferred to the
published IdentDistrib interface using only the almost-sure initial condition.
The hypotheses are exact components of Chapter 6 IsRealLevyProcess. -/
theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [AddGroup E] [MeasurableSub₂ E]
    (P : Measure Ω) (X : NNReal → Ω → E)
    (hmeas : ∀ t : NNReal, Measurable (X t))
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hlaw : ∀ s t : NNReal,
      P.map (fun ω => X (s + t) ω - X s ω) = P.map (X t)) :
    ProbabilityTheory.HasStationaryIncrements X P := by
  intro s t
  have hzeroeq : (fun ω => X t ω - X 0 ω) =ᵐ[P] X t := by
    filter_upwards [hzero] with ω hω
    simp [hω]
  have hmapzero :
      P.map (ProbabilityTheory.increment X 0 t) = P.map (X t) := by
    exact Measure.map_congr hzeroeq
  have heq : P.map (ProbabilityTheory.increment X s (s + t)) =
      P.map (ProbabilityTheory.increment X 0 t) := by
    calc
      P.map (ProbabilityTheory.increment X s (s + t)) =
          P.map (X t) := by
        change P.map (fun ω => X (s + t) ω - X s ω) = P.map (X t)
        exact hlaw s t
      _ = P.map (ProbabilityTheory.increment X 0 t) := hmapzero.symm
  refine ⟨?_, ?_, heq⟩
  · exact ((hmeas (s + t)).sub (hmeas s)).aemeasurable
  · exact ((hmeas t).sub (hmeas 0)).aemeasurable
