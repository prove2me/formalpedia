-- Prove2me | Definitions.hex_21.hex_8c.Def_AnonPricingLarge_IsConstNegVV
-- name    : AnonPricingLarge_IsConstNegVV
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:32:58.054238+00:00
-- url     : https://prove2.me/theorems/218cc900-bc47-59ea-b949-62c2d385bbf6
-- title:
--   Constant negative virtual value distribution
-- statement:
--   **Constant negative virtual value distribution** (Section 3.1): there is $z<0$ with $\phi(v)=z$ whenever $\phi(v)\le0$, where $\phi(v)=v-(1-F(v))/f(v)$.
--
--   Density-free reading: for some $b\ge0$ ($b=-1/z$) the tail $\Pr[v\ge p]$ equals $1/(1+b\,p)$
--   - either at every price $p\ge0$, with $b>0$ (the case $q^*=0$: the monopoly revenue $1/b$ is not attained);
--   - or at every price $p\in[0,v^*]$, where $v^*$ is a monopoly price: $v^*\Pr[v\ge v^*]=\sup_{p\ge0}p\Pr[v\ge p]$.
--
--   With a density, $\Pr[v\ge p]=1/(1+bp)$ on an interval is exactly $\phi=-1/b$ there; in quantile space it is the affine revenue curve $\widehat R(q)=R(q^*)(1-q)/(1-q^*)$ that the proof of Lemma 2 builds on $[q^*,1]$. $b=0$ covers the point masses $\mathrm{Tri}_{r,1}$, for which the paper's condition is vacuous. Above the monopoly price nothing is required, as in the proof of Lemma 2, which leaves the curve unchanged there.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 3.1, p. 8 (definition before Lemma 2, and proof of Lemma 2)

import Mathlib
import Definitions.hex_36.hex_c9.Def_QuerySampleRev_rStar

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Constant negative virtual value distribution.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Section 3.1, p. 8: "we say that a
distribution `F` is a constant negative virtual value distribution if its virtual value function satisfies the
following condition: there exists a constant `z < 0` such that whenever `ϕ(v) ≤ 0`, it holds that `ϕ(v) = z`",
with `ϕ(v) = v − (1 − F(v))/f(v)` (p. 5). The proof of Lemma 2 (p. 8) builds such a distribution by keeping the
revenue curve above the monopoly quantile `q*` and making it affine, `R̂(q) = R(q*)·(1 − q)/(1 − q*)`, on `[q*, 1]`.

`IsConstNegVV μ` says that, for some `b ≥ 0` (`b = −1/z`), the tail `Pr[v ≥ p]` equals `1/(1 + b·p)`
* either at every price `p ≥ 0` (with `b > 0`): the monopoly revenue `1/b` is not attained (the `q* = 0` case);
* or at every price `p ∈ [0, v*]`, where `v*` is a monopoly price: `v*·Pr[v ≥ v*] = sup_{p≥0} p·Pr[v ≥ p]`.

**Formalization Note.** Density-free reading. With a density, `Pr[v ≥ p] = 1/(1 + b p)` on an interval is exactly
`ϕ(p) = −1/b` there; in quantile space it is the affine revenue curve `R(q) = (1 − q)/b`, i.e. the shape the proof
of Lemma 2 builds below the monopoly price. `b = 0` (no negative virtual value below `v*`) covers the point
masses `Tri_{r,1}`, for which the paper's condition holds vacuously. Above the monopoly price nothing is
required, as in the construction of Lemma 2 (which leaves the curve unchanged there). -/
def IsConstNegVV (μ : Measure ℝ) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧
    ((0 < b ∧ ∀ p : ℝ, 0 ≤ p → μ (Set.Ici p) = ENNReal.ofReal (1 / (1 + b * p))) ∨
     ∃ vstar : ℝ, 0 ≤ vstar ∧ QuerySampleRev.revenue μ vstar = QuerySampleRev.rStar μ ∧
       ∀ p : ℝ, 0 ≤ p → p ≤ vstar → μ (Set.Ici p) = ENNReal.ofReal (1 / (1 + b * p)))

end AnonPricingLarge


