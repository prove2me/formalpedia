-- Prove2me | Definitions.hex_67.hex_c9.Def_SampQueryLB_WarmSLC_ErrorRecursion
-- name    : SampQueryLB_WarmSLC_ErrorRecursion
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-04T06:06:34.208715+00:00
-- url     : https://prove2.me/theorems/67c919f7-8a14-5d76-8dbf-3fb9807dca78
-- title:
--   The error recursion $e_i=\zeta+2^Q(e_{i-1}+\delta)$ of the level induction
-- statement:
--   The error recursion of §5.4.1 of the paper: $e_0=\zeta$ and
--   $$e_i=\zeta+2^{Q}\,(e_{i-1}+\delta)\qquad(1\le i\le h),$$
--   with $\zeta=e^{-Q^2}n^{-300}$ and $\delta=\frac32\zeta M$ as in `zetaP` and `deltaP`. The factor $2^Q$ bounds the number of candidate simulations in Lemma 5.11: there are $\sum_{\tau\le q}2^{\tau-1}=2^q-1<2^Q$ candidate pairs $(\tau,S)$.
--
--   **Formalization Note** The earlier definition `eP` has the factor $2Q$ in place of $2^Q$; the exponent was read as a product. Since $2Q\le2^Q$ for $Q\ge2$ and all terms are nonnegative, $e_i$ of `eP` is at most $e_i$ of this definition for every $i$. The discrepancy was pointed out by shosonoda.
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 45, Lemma 5.9 (PDF p. 48)

import Mathlib
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments

noncomputable section

namespace SampQueryLB.WarmSLC

/-- The error recursion of §5.4.1 as printed: `e_0 = ζ`, `e_i = ζ + 2^Q (e_{i−1} + δ)`.
The factor `2^Q` bounds the number of candidate pairs `(τ, S)` in Lemma 5.11
(`Σ_{τ ≤ q} 2^{τ−1} = 2^q − 1 < 2^Q`). The earlier definition `eP` has the factor `2 Q`,
which came from reading the exponent as a product. -/
def ePow (n : ℕ) : ℕ → ℝ
  | 0 => zetaP n
  | i + 1 => zetaP n + 2 ^ QQ n * (ePow n i + deltaP n)

end SampQueryLB.WarmSLC

end


