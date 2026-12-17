-- Prove2me | Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
-- name    : MultiunitProphetEVT_EVD
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:48:31.561836+00:00
-- url     : https://prove2.me/theorems/dfa9964c-d333-5fd9-91da-169e2555e37a
-- title:
--   The extreme-value distribution $G_\gamma$ (eq. (3))
-- statement:
--   $G_\gamma(x)=\exp\big(-(1+\gamma x)^{-1/\gamma}\big)$ for $1+\gamma x>0$, and $G_0(x)=\exp(-e^{-x})$ (eq. (3), p. 5). Outside $\{1+\gamma x>0\}$ it is extended by $0$ below the support ($\gamma>0$) and by $1$ above it ($\gamma<0$), which makes $G_\gamma$ a continuous distribution function on $\mathbb R$.
--
--   A law $F$ lies in the max-domain of attraction $D_\gamma$ when $F^n(a_nx+b_n)\to G_\gamma(x)$ for some $a_n>0$, $b_n\in\mathbb R$; this is the published `BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)`.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Section 2, eq. (3), p. 5

import Mathlib

namespace MultiunitProphetEVT

/-!
# The extreme-value distribution `G_γ`

Kong and Murthy, *Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics*,
arXiv:2602.18756v2, Section 2, eq. (3), p. 5 (PDF 5).

**Formalization Note.**
* `evdCDF γ x` is `G_γ(x) = exp(−(1 + γx)^{−1/γ})` where `1 + γx > 0`; for `γ = 0` it is the
  Gumbel law `exp(−exp(−x))` ("if γ = 0, the right-hand side is interpreted as exp(−exp(−x))").
* Outside the set `1 + γx > 0` the distribution function is extended in the only way that makes
  it a distribution function: by `0` below the support when `γ > 0` (the support is
  `x > −1/γ`) and by `1` above it when `γ < 0` (the support is `x < −1/γ`). The extension is
  continuous, so `G_γ` is continuous on all of `ℝ`.
* The max-domain of attraction `D_γ` (p. 5: `F^n(a_n x + b_n) → G_γ(x)` with `a_n > 0`) is the
  published `BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)`; the location-scale family of (2)–(3) is
  absorbed into the normalizing sequences `a_n, b_n`.
-/

/-- The extreme-value distribution function `G_γ` of eq. (3) (p. 5), extended by `0` below and
`1` above its support. -/
noncomputable def evdCDF (γ x : ℝ) : ℝ :=
  if γ = 0 then Real.exp (-Real.exp (-x))
  else if 0 < 1 + γ * x then Real.exp (-((1 + γ * x) ^ (-1 / γ)))
  else if 0 < γ then 0 else 1

end MultiunitProphetEVT


