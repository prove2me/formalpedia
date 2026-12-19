-- Prove2me | Definitions.hex_99.hex_c5.Def_PriorAgnosticAgg_fAlphaBeta
-- name    : PriorAgnosticAgg_fAlphaBeta
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T13:53:32.934041+00:00
-- url     : https://prove2.me/theorems/99c5ab56-16a0-5708-a067-d238e8348b52
-- title:
--   Weighted log-odds aggregator $f_{\alpha,\beta}$
-- statement:
--   **Weighted log-odds pooling.** For exponents $\alpha,\beta\in\mathbb R$ and two probability forecasts $x_1,x_2\in(0,1)$ of a binary event, the weighted log-odds aggregator is
--   $$f_{\alpha,\beta}(x_1,x_2)=\frac{1}{1+\bigl(\frac{1-x_1}{x_1}\bigr)^{\alpha}\bigl(\frac{1-x_2}{x_2}\bigr)^{\beta}},\qquad\text{equivalently}\qquad \operatorname{logit} f_{\alpha,\beta}=\alpha\operatorname{logit}x_1+\beta\operatorname{logit}x_2 .$$
--   It generalizes the symmetric log-odds aggregator $f_\alpha=f_{\alpha,\alpha}$ of Definition 3.1 to unequal weights on the two experts. For example, $\alpha+\beta=1$ gives the weighted geometric pooling of the odds, and $\beta=0$ gives an aggregator that follows the first expert.
--
--   At the boundary the same convention as for $f_\alpha$ is used. If a report is $0$ the value is $0$, and if a report is $1$ the value is $1$. The conflicting pair (one report $0$, the other $1$) has probability zero under every information structure and is set to $\tfrac12$.
--
--   **Formalization Note** Powers are real powers (`Real.rpow`).
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (p. 8): log-odds aggregation function f_alpha; weighted generalization

import Mathlib

namespace PriorAgnosticAgg

/-- The weighted log-odds aggregation function `f_{α,β}`: for reports `x₁, x₂ ∈ (0,1)`,
`f_{α,β}(x₁, x₂) = 1 / (1 + ((1 − x₁)/x₁)^α ((1 − x₂)/x₂)^β)`, i.e.
`logit f_{α,β}(x₁, x₂) = α logit x₁ + β logit x₂`.  For `α = β` this is the log-odds aggregator
`f_α` of arXiv:2604.24517v2, Definition 3.1, with the same boundary convention: `f = 0` when a report
is `0`, `f = 1` when a report is `1`, and `1/2` for the (probability-zero) conflicting pair. -/
noncomputable def fAlphaBeta (α β : ℝ) (x₁ x₂ : ℝ) : ℝ :=
  if (x₁ ≤ 0 ∧ 1 ≤ x₂) ∨ (1 ≤ x₁ ∧ x₂ ≤ 0) then 1 / 2
  else if x₁ ≤ 0 ∨ x₂ ≤ 0 then 0
  else if 1 ≤ x₁ ∨ 1 ≤ x₂ then 1
  else 1 / (1 + ((1 - x₁) / x₁) ^ α * ((1 - x₂) / x₂) ^ β)

end PriorAgnosticAgg


