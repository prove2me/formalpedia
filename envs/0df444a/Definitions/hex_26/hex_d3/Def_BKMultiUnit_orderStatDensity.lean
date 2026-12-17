-- Prove2me | Definitions.hex_26.hex_d3.Def_BKMultiUnit_orderStatDensity
-- name    : BKMultiUnit_orderStatDensity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:27.367162+00:00
-- url     : https://prove2.me/theorems/26d3c6c2-0073-507f-9f49-74f8ad032f28
-- title:
--   Uniform order-statistic density $\eta_{m:N}$
-- statement:
--   $\eta_{m:N}$ is the density of the $m$-th smallest of $N$ i.i.d. $U[0,1]$ samples, equivalently of the quantile of the $m$-th highest value (Section 4.3):
--   $$\eta_{m:N}(q)=N\binom{N-1}{m-1}(1-q)^{N-m}q^{m-1}.$$
--   It is used for $m\ge1$. When $m>N$ the formula gives $0$ (binomial convention); the paper's Dirac convention for that case is `orderStatLaw`.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Section 4.3, p. 19

import Mathlib

namespace BKMultiUnit

/-- The density `η_{m:N}` of the `m`-th smallest of `N` i.i.d. `U[0, 1]` samples (equivalently the
quantile of the `m`-th highest value) (Babaioff, Feng and Luo, arXiv:2602.11959v1, Section 4.3,
p. 19 (PDF p. 19)):
`η_{m:N}(q) = N · C(N − 1, m − 1) · (1 − q)^{N − m} · q^{m − 1}`.

Formalization Note. Natural-number exponents and binomial. Used for `1 ≤ m`. When `m > N` the
binomial `C(N − 1, m − 1)` (or the factor `N = 0`) is `0`, so the formula gives `0` (the binomial
convention); the paper's own Dirac convention `η_{m:N} = δ_1` for `m > N` is the measure
`orderStatLaw`. -/
noncomputable def orderStatDensity (m N : ℕ) (q : ℝ) : ℝ :=
  (N : ℝ) * ((N - 1).choose (m - 1) : ℝ) * (1 - q) ^ (N - m) * q ^ (m - 1)

end BKMultiUnit


