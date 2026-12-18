-- Prove2me | solution 1 for StationaryBipMatching.gain_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:51:03.039482+00:00
-- url     : https://prove2.me/submissions/7334f9cf-ea4d-42e1-8b63-a728cda13b29

import Definitions.hex_e0.hex_89.Def_StationaryBipMatching_Model

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

open StationaryBipMatching DynStochMatching.Reward

theorem solution {m k : ℕ} (M : Market m k) (π : MatchingPolicy) : 0 ≤ M.gain π := by
  have hfn : ∀ a b : Fin (m + k), 0 ≤ M.pairRewardFn a b := by
    intro a b
    refine Fin.addCases (fun i => ?_) (fun j => ?_) a <;>
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) b <;>
      simp [Market.pairRewardFn, M.reward_nonneg]
  have hpr : ∀ ω e, 0 ≤ pairReward M.toInstance ω e := by
    intro ω e
    unfold pairReward
    split
    · exact hfn _ _
    · exact le_rfl
  have hneg : ∀ t ω, accumulatedRewardPart M.toInstance π false t ω = 0 := by
    intro t ω
    unfold accumulatedRewardPart
    apply ENNReal.tsum_eq_zero.mpr
    intro e
    split_ifs <;> first
      | rfl
      | exact (False.elim (by assumption))
      | exact ENNReal.ofReal_eq_zero.mpr (by linarith [hpr ω e])
  have hexp : ∀ t, 0 ≤ expectedReward M.toInstance π t := by
    intro t
    unfold expectedReward
    simp only [hneg, lintegral_zero]
    rw [show ((0:ℝ≥0∞) : EReal) = 0 from rfl, sub_zero]
    exact EReal.coe_ennreal_nonneg _
  unfold Market.gain averageReward
  apply le_liminf_of_le
  · isBoundedDefault
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr ht)) (hexp t)
