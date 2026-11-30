-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec9_poisson_hellinger
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:50:29.671144+00:00
-- url     : https://prove2.me/submissions/676f7bd8-f16d-403c-a374-ab28b7343b38

import Theorems.hex_13.hex_67.Thm_IdentityTesting39_ExactRadius_head_poisson_hellinger

open MeasureTheory ProbabilityTheory IdentityTesting39.ExactRadius
open scoped BigOperators

theorem solution {ι : Type} [Fintype ι] (n : ℝ) (p p' : ι → ℝ)
    (hn : 0 ≤ n) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) :
    MarkovChainCLT.tvDist (poissonExperiment n p) (poissonExperiment n p') ≤
      2 * Real.sqrt (n * ∑ i, (Real.sqrt (p i) - Real.sqrt (p' i))^2) := by
  have h := head_poisson_hellinger n hn p p'
  have h0 := Real.sqrt_nonneg (n * ∑ i, (Real.sqrt (p i) - Real.sqrt (p' i))^2)
  linarith
