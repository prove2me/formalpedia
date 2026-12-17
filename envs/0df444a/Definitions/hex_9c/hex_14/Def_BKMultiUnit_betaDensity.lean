-- Prove2me | Definitions.hex_9c.hex_14.Def_BKMultiUnit_betaDensity
-- name    : BKMultiUnit_betaDensity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:30.387036+00:00
-- url     : https://prove2.me/theorems/9c141877-cd39-52b6-934c-9eb47e7b9cb9
-- title:
--   The $\mathrm{Beta}(n+1,t)$ density $p(x)$ of Lemma E.1
-- statement:
--   The density of $X\sim\mathrm{Beta}(n+1,t)$ in Lemma E.1: $p(x)\triangleq\frac{1}{B(n+1,t)}x^n(1-x)^{t-1}$, with $B(n+1,t)=\int_0^1x^n(1-x)^{t-1}\,dx$ written as its defining integral. It is used for $t\ge1$; in the paper $t=t_n$.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma E.1, pp. 37–38

import Mathlib

namespace BKMultiUnit

/-- The **`Beta(n + 1, t)` density** of Lemma E.1 (Babaioff, Feng and Luo, arXiv:2602.11959v1,
Lemma E.1, p. 37 (PDF p. 37)): `p(x) ≜ x^n (1 − x)^{t − 1} / B(n + 1, t)`, with
`B(n + 1, t) = ∫_0^1 x^n (1 − x)^{t − 1} dx` (p. 38).

Formalization Note. The Beta function is written as its defining integral (an interval integral of a
continuous function, so integrable); natural-number exponents, used for `t ≥ 1` (so `t − 1` is the
paper's exponent). The paper's `t` is `t_n`; the definition takes any `t`. -/
noncomputable def betaDensity (n t : ℕ) (x : ℝ) : ℝ :=
  x ^ n * (1 - x) ^ (t - 1) / ∫ y in (0 : ℝ)..1, y ^ n * (1 - y) ^ (t - 1)

end BKMultiUnit


