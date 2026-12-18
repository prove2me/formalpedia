-- Prove2me | Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
-- name    : PriorAgnosticAgg_fAlpha
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:21:23.750098+00:00
-- url     : https://prove2.me/theorems/729e2f0f-f3e4-5fe7-8ab8-758c06e1807b
-- title:
--   Definition 3.1 — log-odds aggregation function f_α
-- statement:
--   For $\alpha \in [0,1]$ and reports $x_1, x_2 \in (0,1)$,
--   $$f_\alpha(x_1, x_2) = \frac{1}{1 + \left(\frac{1-x_1}{x_1}\right)^\alpha \left(\frac{1-x_2}{x_2}\right)^\alpha}, \qquad \operatorname{logit} f_\alpha = \alpha \operatorname{logit} x_1 + \alpha \operatorname{logit} x_2 .$$
--
--   **Formalization Note** At reports $0$ or $1$ the printed formula is undefined; the extended log-odds convention ($\operatorname{logit} 0 = -\infty$, $\operatorname{logit} 1 = +\infty$) is used: for $\alpha > 0$, $f_\alpha = 0$ when a report is $0$ and $f_\alpha = 1$ when a report is $1$. The conflicting pair (one report $0$, the other $1$) has probability zero under every information structure and is set to $1/2$. Only positive $\alpha$ is used in the mission.
-- source:
--   Zhi Chen, Cheng Peng and Wei Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, Definition 3.1, p. 8

import Mathlib

namespace PriorAgnosticAgg

/-- The log-odds aggregation function `f_α` (arXiv:2604.24517v2, Definition 3.1, p. 8):
for reports `x₁, x₂ ∈ (0,1)`,
`f_α(x₁, x₂) = 1 / (1 + ((1 − x₁)/x₁)^α ((1 − x₂)/x₂)^α)`, i.e.
`logit f_α(x₁, x₂) = α logit x₁ + α logit x₂`.

Boundary convention (the printed formula divides by `0` at reports `0`, `1`): the extended log-odds
`logit 0 = −∞`, `logit 1 = +∞`, with `f = 0` when the extended sum is `−∞` and `f = 1` when it is
`+∞`; for `α > 0` this gives `f = 0` when a report is `0` and `f = 1` when a report is `1`.  The pair
of conflicting extremes (one report `0`, the other `1`) has probability zero under every information
structure and is set to `1/2`. -/
noncomputable def fAlpha (α : ℝ) (x₁ x₂ : ℝ) : ℝ :=
  if (x₁ ≤ 0 ∧ 1 ≤ x₂) ∨ (1 ≤ x₁ ∧ x₂ ≤ 0) then 1 / 2
  else if x₁ ≤ 0 ∨ x₂ ≤ 0 then 0
  else if 1 ≤ x₁ ∨ 1 ≤ x₂ then 1
  else 1 / (1 + ((1 - x₁) / x₁) ^ α * ((1 - x₂) / x₂) ^ α)

end PriorAgnosticAgg


