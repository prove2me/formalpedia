-- Prove2me | solution 1 for Mata2024.Bridges.rawPathEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:50:50.890833+00:00
-- url     : https://prove2.me/submissions/02bf6116-1954-4244-9d3a-4eab651236de

import Theorems.hex_8a.hex_42.Thm_Mata2024_Bridges_rawDyadicPathEvaluator
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution :
    ∃ G : ℝ≥0×(ℝ≥0→ℝ) → ℝ, Measurable G ∧
      ∀ Y : ℝ≥0→ℝ, (∀ t, ContinuousWithinAt Y (Ici t) t) → ∀ t, G (t,Y) = Y t := by
  obtain ⟨G,hm,H⟩ := Mata2024.Bridges.rawDyadicPathEvaluator
    (fun k j (Y : ℝ≥0→ℝ) => Y ((j:ℝ≥0)/(2:ℝ≥0)^k)) (fun k j => measurable_pi_apply _)
  exact ⟨G,hm,fun Y h => H Y Y (fun _ _ => rfl) h⟩
