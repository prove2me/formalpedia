-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T17:19:36.13237+00:00
-- url     : https://prove2.me/submissions/e70064e3-2dfd-47b9-9ca5-93c7a37270d3

import Mathlib
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
      LevyFoundations.IsLevyProcess X P → ProbabilityTheory.IsLevyProcess X P := by
  intro Ω _ P X h
  exact ⟨h.start_zero, h.indep_increments, h.stationary_increments, h.cadlag_ae⟩
