-- Prove2me | Definitions.hex_78.hex_7d.Def_CCProphetSec_pTau
-- name    : CCProphetSec_pTau
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:59:17.687259+00:00
-- url     : https://prove2.me/theorems/787dfccf-b3c3-55b1-88ec-0046240583fd
-- title:
--   Stopping probability p_τ(t, F) of one reward
-- statement:
--   $$p_\tau(t,F)=\Pr[t_1<t\wedge V_1>\tau(t_1)]=\int_0^t\big(1-F(\tau(s))\big)\,ds,$$ where $F$ is given by its CDF (so $p_\tau(t,\sqrt[n]{D})$ uses the CDF $D(\cdot)^{1/n}$ directly).
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2.1, p. 8

import Mathlib

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **The stopping probability `p_τ(t, F)` of one reward.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2.1, p. 8 (PDF 8): "Given `F_1, …, F_n`, and `t ∈ [0, 1]`, and a non-increasing
function `τ : [0, 1] → R`, let `p_τ(t, F_1, …, F_n)` be the probability that the algorithm defined
by `τ` stops before time `t`. I.e., for a single distribution it holds that
`p_τ(t, F_1) = Pr[t_1 < t ∧ V_1 > τ(t_1)] = E[1[t_1 < t](1 − F_1(τ(t_1)))]`".

`pTau τ t G = ∫_0^t (1 − G(τ(s))) ds`, where `G` is the CDF of the reward's distribution.

**Formalization Note.**
* The argument is the CDF `G` (the paper identifies a distribution with its CDF, p. 8, and `p_τ`
  depends on the distribution only through it). So `p_τ(t, ⁿ√D)` is `pTau τ t (fun x => G x ^ (1/n))`
  without constructing the root law as a measure.
* With `t_1 ~ Unif[0,1]` and `t ∈ [0, 1]`, `E[1[t_1 < t](1 − F_1(τ(t_1)))] = ∫_0^t (1 − F_1(τ(s))) ds`.
* `τ` is not required to be non-increasing: Lemmas 2.1, 2.2 and Corollary 2.1 are stated "for every
  threshold function `τ : [0, 1] → R≥0`". It is defined on `ℝ`; only `[0, t]` is used. -/
noncomputable def pTau (τ : ℝ → ℝ≥0) (t : ℝ) (G : ℝ≥0 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (1 - G (τ s))

end CCProphetSec


