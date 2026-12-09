-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.poissonRuinMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:59:21.480482+00:00
-- url     : https://prove2.me/submissions/e5358266-73df-4a6e-a868-c22da6714095

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem solution {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (T : ℕ → Ξ → ℝ≥0) (hT : ∀ n, Measurable (T n))
    (U : ℝ≥0 → Ω → ℝ) (ω : Ω) (hU : Measurable (fun t => U t ω)) :
    Measurable (poissonRuin U T ω) := by
  have heq : poissonRuin U T ω = fun η =>
      ⨅ n, if U (T n η) ω < 0 then (T n η : ℝ≥0∞) else ⊤ := by
    funext η
    unfold poissonRuin
    congr 1
    ext n
    by_cases h : U (T n η) ω < 0 <;> simp [h]
  rw [heq]
  apply Measurable.iInf
  intro n
  exact ((ENNReal.continuous_coe.measurable.comp (hT n)).ite
    (measurableSet_lt (hU.comp (hT n)) measurable_const) measurable_const)
