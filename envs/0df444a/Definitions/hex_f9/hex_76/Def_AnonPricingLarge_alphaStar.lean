-- Prove2me | Definitions.hex_f9.hex_76.Def_AnonPricingLarge_alphaStar
-- name    : AnonPricingLarge_alphaStar
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:13.760901+00:00
-- url     : https://prove2.me/theorems/f976e95f-1391-5ebc-afd7-39eefba80285
-- title:
--   $\alpha_k=Q^{*-1}_k(k)$ (equation (8))
-- statement:
--   Equation (8): $\alpha:=Q^{-1}(k)$. Here $\alpha_k=\inf\{x>1/k:\ Q^*_k(x)\le k\}$; $Q^*_k$ decreases from $+\infty$ (as $x\downarrow1/k$) to $0$, so this is the point where $Q^*_k=k$.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 3.3, equation (8), p. 16

import Mathlib
import Definitions.hex_5b.hex_2f.Def_AnonPricingLarge_QStar

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **`α = Q^{−1}(k)` (equation (8)).** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Section 3.3, equation (8), p. 16: "`α := Q^{−1}(k)`".

`alphaStar k = inf{x > 1/k : Q*_k(x) ≤ k}`.

**Formalization Note.** `Q*_k` decreases continuously from `+∞` (as `x ↓ 1/k`, p. 15: "`Q(1/k) = +∞`") to `0`
(`Q(+∞) = 0`), so the infimum is the unique `x` with `Q*_k(x) = k` wherever `Q*_k` is strictly decreasing, and the
left end of the level set otherwise. -/
noncomputable def alphaStar (k : ℕ) : ℝ :=
  sInf {x : ℝ | 1 / (k : ℝ) < x ∧ QStar k x ≤ k}

end AnonPricingLarge


