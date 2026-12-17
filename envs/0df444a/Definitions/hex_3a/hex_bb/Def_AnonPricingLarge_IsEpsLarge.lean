-- Prove2me | Definitions.hex_3a.hex_bb.Def_AnonPricingLarge_IsEpsLarge
-- name    : AnonPricingLarge_IsEpsLarge
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:58:56.397908+00:00
-- url     : https://prove2.me/theorems/3abbddc9-1b81-50a6-9b77-01f53de0933f
-- title:
--   $\varepsilon$-large market (Definition 3)
-- statement:
--   **Definition 3.** The instance $F$ has an **$\varepsilon$-large market** if for every agent $i$, $R_i(q_i^*)\le\varepsilon\cdot\mathrm{OPT}(F)$, where $R_i(q_i^*)$ is agent $i$'s monopoly revenue (the maximum of the revenue curve $R_i(q)=q\,v_i(q)$, Section 2) and $\mathrm{OPT}$ is the $k$-unit optimal revenue.
--
--   The monopoly revenue is the published $r^*(F_i)=\sup_{p\ge0}p\Pr[v_i\ge p]$ (`QuerySampleRev.rStar`); for a value law this equals the maximum of the revenue curve, and it gives $r^*$ for the triangular laws with $q^*=0$, whose maximum is not attained. The range $\varepsilon\in(0,1]$ is a hypothesis of the results that use the predicate.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Definition 3, p. 6

import Mathlib
import Definitions.hex_36.hex_c9.Def_QuerySampleRev_rStar
import Definitions.hex_d6.hex_ba.Def_AnonPricingLarge_OPT

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **`ε`-large market (Definition 3).** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Definition 3, p. 6: "For any `ε ∈ (0, 1]`,
the instance `F` has a `ε`-large market if for any agent `i`, `R_i(q*_i) ≤ ε · OPT(F)`." Here `R_i(q*_i)` is agent
`i`'s monopoly revenue, the maximum of the revenue curve `R_i(q) = q · v_i(q)` (p. 5).

`IsEpsLarge k ε F` says `r*(F_i) ≤ ε · OPT_k(F)` for every agent `i`, where `r*(μ) = sup_{p ≥ 0} p · Pr_{v∼μ}[v ≥ p]`
is the published `QuerySampleRev.rStar` and `OPT_k` is the `k`-unit optimal revenue.

**Formalization Note.** The monopoly revenue `max_q R_i(q)` is written as the supremum over prices of
`p · Pr[v ≥ p]`; for a value distribution the two coincide (`q · v(q) ≤ v(q) · Pr[v ≥ v(q)]`, and every price's
revenue is approached by quantiles), and the supremum also covers curves whose maximum is not attained
(triangular laws with `q* = 0`, whose monopoly revenue is `r*`, footnote 2). The range `ε ∈ (0, 1]` is a
hypothesis of the results that use the predicate. -/
def IsEpsLarge {n : ℕ} (k : ℕ) (ε : ℝ) (F : Fin n → ProbabilityMeasure ℝ) : Prop :=
  ∀ i, QuerySampleRev.rStar (F i : Measure ℝ) ≤ ENNReal.ofReal ε * OPT k F

end AnonPricingLarge


