-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_heuristic_prior_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:47:25.373802+00:00
-- url     : https://prove2.me/submissions/6f49583b-845b-44ce-8772-08217d7a8e9d

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

/-- The Heuristic Prior scheme of Arieli et al. (2018): the Bayesian forecast `g(μ̂, x₁, x₂)` with prior
proxy `μ̂ = 0.49 (x₁ + x₂) + 0.02 · 𝟙[x₁ + x₂ > 1]`. -/
theorem binRegret_heuristic_prior_ge :
    (3028 : ℝ) / 100000 ≤ binRegret (fun x₁ x₂ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ))
      (19/100) 1 (19/40) (7/25) 1 (18/25) 0 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (3028 : ℝ) / 100000 ≤ binRegret (fun x₁ x₂ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ))
      (19/100) 1 (19/40) (7/25) 1 (18/25) 0 :=
  binRegret_heuristic_prior_ge
