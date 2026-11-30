-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.posterior_sampling_bayes_regret
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:01:01.560042+00:00
-- url     : https://prove2.me/submissions/45db8b34-1e3a-4fc9-8b42-4c2811cbdd15

import Theorems.hex_ca.hex_4d.Thm_FoundationsRL_PosteriorSampling_regret_le_sqrt_info_gain
import Theorems.hex_68.hex_1b.Thm_FoundationsRL_PosteriorSampling_sum_infoGain_le_log

open MeasureTheory ProbabilityTheory BanditAlgorithm FoundationsRL.PosteriorSampling

theorem solution {A : ℕ} [NeZero A]
    (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A)
    (hμ : RewardsInUnitInterval μ) (π : BanditPolicy A) (T : ℕ)
    (hπ : IsPosteriorSampling μ sel π T) :
    bayesRegret μ sel π T ≤ Real.sqrt ((A : ℝ) * T * Real.log A) := by
  refine (regret_le_sqrt_info_gain μ sel hμ π T hπ).trans (Real.sqrt_le_sqrt ?_)
  obtain ⟨-, h1, h2⟩ := sum_infoGain_le_log μ sel π T
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)
