-- Prove2me | Definitions.hex_6a.hex_1c.Def_BKMultiUnit_IsMonopolyReserve
-- name    : BKMultiUnit_IsMonopolyReserve
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:49.611455+00:00
-- url     : https://prove2.me/theorems/6a1c86e8-63a2-5b09-9417-f6621ee298b2
-- title:
--   Monopoly reserve: $r^*\in\arg\max_{p\ge0}p\,(1-F(p))$
-- statement:
--   A **monopoly reserve** of $F$ (Lemma 2.1, Definition 2.3) is a price $r^*\ge0$ maximizing the single-buyer revenue: $p\,(1-F(p))\le r^*(1-F(r^*))$ for every $p\ge0$, where $1-F(p)=\Pr[x\ge p]$. Its monopoly quantile is $q^*=1-F(r^*)$. Membership of $r^*$ in the support is not required here; the standing assumption that a maximizer exists in $\mathrm{supp}(F)$ is a clause of $\mathcal F_{(\lambda\text{-Reg})}$.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma 2.1, p. 9; Definition 2.3, p. 11

import Mathlib
import Definitions.hex_f5.hex_ca.Def_BKMultiUnit_cdfLeft

open MeasureTheory

namespace BKMultiUnit

/-- `r` is a **monopoly reserve** of `F`: `r ∈ argmax_{p ≥ 0} p · (1 − F(p))`
(Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma 2.1, p. 9 (PDF p. 9); Definition 2.3, p. 11), with `F(p) = Pr[x < p]`, so
`1 − F(p) = Pr[x ≥ p]` and `p · (1 − F(p))` is the revenue of posting `p` to one buyer.

Formalization Note. No requirement that `r` lie in the support; the paper's standing assumption that
some maximizer lies in `supp(F)` is a clause of `lambdaRegClass`. The corresponding monopoly
quantile is `q* = 1 − F(r)`. -/
def IsMonopolyReserve (μ : Measure ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ p : ℝ, 0 ≤ p → p * (1 - cdfLeft μ p) ≤ r * (1 - cdfLeft μ r)

end BKMultiUnit


