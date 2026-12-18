-- Prove2me | solution 1 for PriorAgnosticAgg.kong_one_eq_bayes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:23:42.066807+00:00
-- url     : https://prove2.me/submissions/e0f57031-bde0-488d-8641-ba8c1e55fe38

import Mathlib

namespace PriorAgnosticAgg

/-- Section 3.3 remark (arXiv:2604.24517v2, p. 16): at `λ̂ = 1` the Kong et al. (2024) aggregator of
Eq. (7), `(1−μ̂)^{2λ̂−1} x₁x₂ / ((1−μ̂)^{2λ̂−1} x₁x₂ + μ̂^{2λ̂−1} (1−x₁)(1−x₂))`, is the Bayesian aggregator
`g(μ̂, x₁, x₂) = x₁x₂(1−μ̂) / (x₁x₂(1−μ̂) + (1−x₁)(1−x₂)μ̂)` with prior `μ̂`; with `μ̂ = (x₁+x₂)/2` it is
the Average Prior scheme of Arieli et al. (2018). -/
theorem kong_one_eq_bayes (μ x₁ x₂ : ℝ) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) ^ (2 * (1:ℝ) - 1) * x₁ * x₂ /
        ((1 - μ) ^ (2 * (1:ℝ) - 1) * x₁ * x₂ + μ ^ (2 * (1:ℝ) - 1) * (1 - x₁) * (1 - x₂))
      = x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ) := by
  have h : (2 * (1:ℝ) - 1) = 1 := by norm_num
  rw [h, Real.rpow_one, Real.rpow_one]
  have e1 : (1 - μ) * x₁ * x₂ = x₁ * x₂ * (1 - μ) := by ring
  have e2 : μ * (1 - x₁) * (1 - x₂) = (1 - x₁) * (1 - x₂) * μ := by ring
  rw [e1, e2]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (μ x₁ x₂ : ℝ) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) ^ (2 * (1:ℝ) - 1) * x₁ * x₂ /
        ((1 - μ) ^ (2 * (1:ℝ) - 1) * x₁ * x₂ + μ ^ (2 * (1:ℝ) - 1) * (1 - x₁) * (1 - x₂))
      = x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ) :=
  kong_one_eq_bayes μ x₁ x₂ hμ hμ1
