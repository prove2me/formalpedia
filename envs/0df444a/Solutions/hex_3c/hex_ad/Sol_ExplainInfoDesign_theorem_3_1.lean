-- Prove2me | solution 1 for ExplainInfoDesign.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:35:12.414486+00:00
-- url     : https://prove2.me/submissions/64c07188-a636-4181-88f6-48f4eb1a8121

import Theorems.hex_9f.hex_c0.Thm_ExplainInfoDesign_theorem_3_1_lower
import Theorems.hex_8e.hex_10.Thm_ExplainInfoDesign_theorem_3_1_upper
open MeasureTheory Set ExplainInfoDesign

theorem solution :
    (∀ (F : Measure ℝ) (u : ℝ → ℝ), IsContinuousPrior stateInterval F →
        IsUtility stateInterval u → ∀ K : ℕ, 2 ≤ K → OPT F u K ≤ 2 * OPTpart F u K) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (F : Measure ℝ) (u : ℝ → ℝ), IsContinuousPrior stateInterval F ∧
        IsUtility stateInterval u ∧ ∀ K : ℕ, 2 ≤ K →
          0 < OPT F u K ∧ OPTpart F u K ≤ (1 / 2 + ε) * OPT F u K) :=
  ⟨fun F u hF hu K hK => theorem_3_1_lower F u hF hu K hK, fun ε hε => theorem_3_1_upper ε hε⟩
