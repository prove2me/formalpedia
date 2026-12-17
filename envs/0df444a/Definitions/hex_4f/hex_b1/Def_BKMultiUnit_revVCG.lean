-- Prove2me | Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
-- name    : BKMultiUnit_revVCG
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:41.946013+00:00
-- url     : https://prove2.me/theorems/4fb1dd03-69cf-5075-9208-9da0384393ac
-- title:
--   VCG Auction revenue $\mathrm{RevVCG}_{m:N}(F)$ (Definition 2.1)
-- statement:
--   **Definition 2.1 (VCG Auction).** With $m$ units and $N$ buyers, the $m$ highest-value buyers each get one unit and each pays the $(m+1)$-highest value. $\mathrm{RevVCG}_{m:N}(F)$ is its expected revenue $\mathbb E[m\cdot V_{(m+1)}]$ when the $N$ values are i.i.d. from $F$.
--
--   Defined from the mechanism in value space: the integral of $m$ times the $(m+1)$-th highest value against the product law $F^{\otimes N}$. Ties do not affect the revenue. When $N\le m$ the price, and hence the revenue, is $0$. The value lies in $[0,\infty]$.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Definition 2.1, p. 10; notation RevX_{m:n}, p. 9

import Mathlib
import Definitions.hex_47.hex_d9.Def_BKMultiUnit_kthHighest

open MeasureTheory
open scoped ENNReal

namespace BKMultiUnit

/-- **Expected revenue of the VCG Auction**, `RevVCG_{m:N}(F)` (Babaioff, Feng and Luo,
arXiv:2602.11959v1, Definition 2.1, p. 10 (PDF p. 10), with the `RevX_{m:n}(F)` notation of p. 9):
with `m` units and `N` buyers whose values are i.i.d. from `F`, the `m` highest-value buyers each
get one unit and each pays the `(m+1)`-highest value; the revenue is `m · V_(m+1)`.

Formalization Note. Defined from the mechanism in value space: the lower Lebesgue integral of
`m · (m+1)-th highest value` against the product law `μ^N` of `N` i.i.d. values (`Measure.pi`).
Ties are broken arbitrarily, which does not affect the revenue. When `N ≤ m` there is no
`(m+1)`-th value and the price (hence the revenue) is `0`. Valued in `ℝ≥0∞`, so no integrability
side condition is needed. -/
noncomputable def revVCG (m N : ℕ) (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ v, (m : ℝ≥0∞) * kthHighest (m + 1) v ∂(Measure.pi fun _ : Fin N => μ)

end BKMultiUnit


