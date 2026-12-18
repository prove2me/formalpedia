-- Prove2me | Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre
-- name    : PriorAgnosticAgg_fPre
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T07:43:02.850005+00:00
-- url     : https://prove2.me/theorems/21e8509c-2eee-57aa-b18b-c6090c8aeab3
-- title:
--   Precision-weighted average scheme $f_{\mathrm{pre}}$
-- statement:
--   The precision-weighted average aggregation scheme of Arieli, Babichenko and Smorodinsky (2018), which arXiv:2604.24517v2 (Section 4.1) shows is robust-optimal for Blackwell-ordered information structures even when the state space is unknown.
--
--   For a forecast $x\in(0,1)$ its *precision* is the inverse variance
--   $$\varphi(x)=\frac{1}{x(1-x)}.$$
--   For reports $x_1,x_2\in(0,1)$ the scheme is
--   $$f_{\mathrm{pre}}(x_1,x_2)=\begin{cases}\dfrac{\sqrt{\varphi(x_1)}\,x_1+\sqrt{\varphi(x_2)}\,x_2}{\sqrt{\varphi(x_1)}+\sqrt{\varphi(x_2)}}, & |x_1-x_2|>0.4,\\[2ex] \dfrac{\varphi(x_1)\,x_1+\varphi(x_2)\,x_2}{\varphi(x_1)+\varphi(x_2)}, & |x_1-x_2|\le 0.4.\end{cases}$$
--   So it is a weighted average of the two reports, which puts more weight on the more confident (more extreme) forecast; for widely separated reports the weights are softened to square-root precisions.
--
--   Boundary convention (Arieli et al. 2018): $f(0,x)=f(x,0)=0$ for $x<1$, $f(1,x)=f(x,1)=1$ for $x>0$, and $f(0,1)=f(1,0)=\tfrac12$; the last pair has probability zero under every information structure.
--
--   **Formalization Note** `precision x = 1/(x(1-x))`; outside $(0,1)^2$ the definition follows the boundary convention above (reports never leave $[0,1]$).
-- source:
--   arXiv:2604.24517v2, Section 4.1, p. 17 (definition of f_pre); Arieli, Babichenko, Smorodinsky 2018, Robust Forecast Aggregation, arXiv:1710.02838, precision scheme

import Mathlib

namespace PriorAgnosticAgg

/-- Precision `φ(x) = 1/(x(1−x))` of a forecast `x ∈ (0,1)` (arXiv:2604.24517v2, p. 17). -/
noncomputable def precision (x : ℝ) : ℝ := 1 / (x * (1 - x))

/-- The precision-weighted average scheme `f_pre` of Arieli, Babichenko and Smorodinsky (2018), used in
arXiv:2604.24517v2, Section 4.1, p. 17: for reports `x₁, x₂ ∈ (0,1)`,
`f_pre = (√φ(x₁) x₁ + √φ(x₂) x₂)/(√φ(x₁) + √φ(x₂))` if `|x₁ − x₂| > 0.4`, and
`f_pre = (φ(x₁) x₁ + φ(x₂) x₂)/(φ(x₁) + φ(x₂))` if `|x₁ − x₂| ≤ 0.4`.
Boundary handling (Arieli et al. 2018): `f(0, x) = f(x, 0) = 0` for `x < 1`, `f(1, x) = f(x, 1) = 1` for
`x > 0`, and `f(0, 1) = f(1, 0) = 1/2`. -/
noncomputable def fPre (x₁ x₂ : ℝ) : ℝ :=
  if (x₁ ≤ 0 ∧ 1 ≤ x₂) ∨ (1 ≤ x₁ ∧ x₂ ≤ 0) then 1 / 2
  else if x₁ ≤ 0 ∨ x₂ ≤ 0 then 0
  else if 1 ≤ x₁ ∨ 1 ≤ x₂ then 1
  else if |x₁ - x₂| ≤ 0.4 then
    (precision x₁ * x₁ + precision x₂ * x₂) / (precision x₁ + precision x₂)
  else
    (Real.sqrt (precision x₁) * x₁ + Real.sqrt (precision x₂) * x₂) /
      (Real.sqrt (precision x₁) + Real.sqrt (precision x₂))

end PriorAgnosticAgg


