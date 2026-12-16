-- Prove2me | solution 1 for Chemotaxis.Paper1.paper1_Theorem_1_2_paperDatum_of_chi_lt_half
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:47:28.958659+00:00
-- url     : https://prove2.me/submissions/e903d392-3a99-4a1e-a645-769c17699209

import Mathlib
import Theorems.hex_b1.hex_45.Thm_Chemotaxis_Paper1_paper1_Theorem_1_2_chi_nonpos_paperDatum
import Theorems.hex_a5.hex_a0.Thm_Chemotaxis_Paper1_paper1_Theorem_1_2_chi_pos_paperDatum_of_lt_half_critical

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem solution
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hbranch : p.χ ≤ 0 ∨ (0 < p.χ ∧ p.χ < 1 / 2 ∧ p.α = p.m + p.γ - 1)) :
    ∃ cStarStar : ℝ → ℝ,
      ∃ budget : WaveStabilityBudget p cStarStar,
        StabilitySpeedThresholdFamilyAsymptotic p cStarStar ∧
        stabilitySpeedBaseline p ≤ cStarStar p.χ ∧
        ∀ c : ℝ, cStarStar p.χ < c →
        ∀ U V : ℝ → ℝ,
          IsTravelingWave p c U V →
          TravelingWaveRegularity p c U V →
          HasStrictWaveUpperTailBound p c U →
          (∃ kappaOne, kappa c < kappaOne ∧ kappaOne < 1 ∧
            HasWaveRightTailAsymptotic c kappaOne U) →
          ∀ eta : ℝ, weightRootMinus c budget.A budget.B < eta →
            eta < stabilityWeightCap p →
            ∀ u₀ : ℝ → ℝ,
              PaperNonnegativeInitialDatum u₀ →
              StrictlyPositiveAtLeft u₀ →
              WeightedL2InitialCloseness eta u₀ U →
              ∃ u v : ℝ → ℝ → ℝ,
                IsGlobalCauchySolutionFrom p u₀ u v ∧
                CoMovingWeightedL2Convergence eta c u U ∧
                UniformMovingFrameConvergence c u U := by
  rcases hbranch with hnonpos | ⟨hpos, hhalf, hcritical⟩
  · exact paper1_Theorem_1_2_chi_nonpos_paperDatum p hregime hnonpos
  · exact paper1_Theorem_1_2_chi_pos_paperDatum_of_lt_half_critical p hregime hpos hhalf hcritical
