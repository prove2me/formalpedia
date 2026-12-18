-- Prove2me | Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
-- name    : PriorAgnosticAgg_fAlphaGamma
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:21:35.23343+00:00
-- url     : https://prove2.me/theorems/d9e19b05-2044-5ae5-b65c-7dac7910f8fc
-- title:
--   Definition 5.2 — generalized log-odds aggregation function f_{α,γ}
-- statement:
--   For a prior mean $\mu \in (0,1)$, $\alpha \in [0,1]$, $\gamma \in [-1,1]$ and reports $x_1, x_2 \in (0,1)$,
--   $$f_{\alpha,\gamma}(x_1, x_2) = \frac{1}{1 + \left(\frac{\mu}{1-\mu}\right)^\gamma \left(\frac{1-x_1}{x_1}\right)^\alpha \left(\frac{1-x_2}{x_2}\right)^\alpha}, \qquad \operatorname{logit} f_{\alpha,\gamma} = \alpha \operatorname{logit} x_1 + \alpha \operatorname{logit} x_2 - \gamma \operatorname{logit}\mu .$$
--
--   **Formalization Note** Extended log-odds convention at the boundary (for $\alpha > 0$): $\mu \le 0$ gives $0$ and $\mu \ge 1$ gives $1$ (a prior mean $0$ or $1$ forces both reports to equal $\mu$ almost surely, and with $2\alpha - \gamma > 0$ the extended sum is $\mp\infty$); for $\mu \in (0,1)$ a report $0$ gives $0$, a report $1$ gives $1$, and the probability-zero conflicting pair is set to $1/2$.
-- source:
--   Zhi Chen, Cheng Peng and Wei Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, Definition 5.2, p. 23

import Mathlib

namespace PriorAgnosticAgg

/-- The generalized log-odds aggregation function `f_{α,γ}` with prior mean `μ`
(arXiv:2604.24517v2, Definition 5.2, p. 23): for `μ ∈ (0,1)` and reports `x₁, x₂ ∈ (0,1)`,
`f_{α,γ}(x₁, x₂) = 1 / (1 + (μ/(1 − μ))^γ ((1 − x₁)/x₁)^α ((1 − x₂)/x₂)^α)`, i.e.
`logit f_{α,γ}(x₁, x₂) = α logit x₁ + α logit x₂ − γ logit μ`.

Boundary convention (extended log-odds, `logit 0 = −∞`, `logit 1 = +∞`, `f = 0` at `−∞`, `f = 1` at
`+∞`), for `α > 0`:
* `μ ≤ 0` gives `0` and `μ ≥ 1` gives `1` (a prior mean `0` or `1` makes both reports equal to `μ`
  almost surely, and with `2α − γ > 0` the extended sum is then `∓∞`);
* for `μ ∈ (0,1)`, a report `0` gives `0` and a report `1` gives `1`; the conflicting pair (one report
  `0`, the other `1`) has probability zero and is set to `1/2`. -/
noncomputable def fAlphaGamma (α γ μ : ℝ) (x₁ x₂ : ℝ) : ℝ :=
  if μ ≤ 0 then 0
  else if 1 ≤ μ then 1
  else if (x₁ ≤ 0 ∧ 1 ≤ x₂) ∨ (1 ≤ x₁ ∧ x₂ ≤ 0) then 1 / 2
  else if x₁ ≤ 0 ∨ x₂ ≤ 0 then 0
  else if 1 ≤ x₁ ∨ 1 ≤ x₂ then 1
  else 1 / (1 + (μ / (1 - μ)) ^ γ * ((1 - x₁) / x₁) ^ α * ((1 - x₂) / x₂) ^ α)

end PriorAgnosticAgg


