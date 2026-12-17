-- Prove2me | Definitions.hex_2f.hex_e6.Def_CCProphetSec_lexCdf
-- name    : CCProphetSec_lexCdf
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:15:54.164466+00:00
-- url     : https://prove2.me/theorems/2fe6af3e-ea8c-551a-beca-b02ec8dde85b
-- title:
--   Pr[OPT ≤ (x, u)] on the tie-broken instance
-- statement:
--   Pairing each $V_i$ with an independent mark $U_i\sim\mathrm{Unif}[0,1]$ and ordering pairs lexicographically makes every distribution continuous. `lexCdf F x u` is $\Pr[(V_i,U_i)\le_{\mathrm{lex}}(x,u)\ \forall i]$, which equals $\prod_i(\Pr[V_i<x]+u\Pr[V_i=x])$ for $u\in[0,1]$; at $u=1$ it is $\Pr[\mathrm{OPT}\le x]$.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, pp. 7–8

import Mathlib
import Definitions.hex_81.hex_4a.Def_CCProphetSec_unif01

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **`Pr[OPT ≤ (x, u)]` on the tie-broken instance.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, p. 7 (PDF 7): blind algorithms use "`τ(t) = max{x | Pr[OPT ≤ x] ≤ α(t)}`"; p. 8:
"we assume … that all of the distributions are continuous. This assumption can be made without loss
by allowing the algorithms to use randomization to break ties … This assumption implies that … it
holds that `Pr[OPT ≤ τ(t)] = α(t)`".

Each reward `V_i` is paired with an independent mark `U_i ~ Unif[0,1]` and the pairs are compared
lexicographically; `lexCdf F x u` is the probability that every pair `(V_i, U_i)` is `≤ (x, u)`
lexicographically, i.e. that the lexicographic maximum `OPT` of the tie-broken instance is
`≤ (x, u)`.

**Formalization Note.** Under independence this equals
`∏_i (Pr[V_i < x] + u · Pr[V_i = x])` for `u ∈ [0, 1]`, and `lexCdf F x 1 = Pr[max_i V_i ≤ x]`, the
paper's `Pr[OPT ≤ x]`. It is continuous and non-decreasing in `u`, which is what makes the
tie-broken instance continuous. Real-valued (`toReal` of a probability). -/
noncomputable def lexCdf {n : ℕ} (F : Fin n → Measure ℝ≥0) (x : ℝ≥0) (u : ℝ) : ℝ :=
  ((Measure.pi fun i => (F i).prod unif01) {w | ∀ i, toLex (w i) ≤ toLex (x, u)}).toReal

end CCProphetSec


