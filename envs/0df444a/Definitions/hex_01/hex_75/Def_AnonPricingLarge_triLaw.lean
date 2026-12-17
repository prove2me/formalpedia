-- Prove2me | Definitions.hex_01.hex_75.Def_AnonPricingLarge_triLaw
-- name    : AnonPricingLarge_triLaw
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:31:56.469476+00:00
-- url     : https://prove2.me/theorems/01759728-0b31-56a8-bf09-6f36f611627f
-- title:
--   Triangular distribution $\mathrm{Tri}_{r^*,q^*}$ (Definition 4)
-- statement:
--   **Definition 4.** For $q^*\in[0,1]$ and $r^*>0$, $\mathrm{Tri}_{r^*,q^*}$ has CDF
--   $$\mathrm{Tri}_{r^*,q^*}(v)=\begin{cases}1 & v\ge r^*/q^*,\\[2pt] 1-\dfrac{1}{1+\frac{v}{r^*}(1-q^*)} & v\in[0,r^*/q^*),\end{cases}$$
--   and for $q^*=0$ (footnote 2) $r^*/q^*=+\infty$: no atom, CDF $1-1/(1+v/r^*)$ on $[0,\infty)$.
--
--   In Lean the law is given by its density and atom: for $q^*=0$, density $r^*/(r^*+v)^2$ on $[0,\infty)$; otherwise, with $a=r^*/(1-q^*)$, density $a/(a+v)^2$ on $[0,r^*/q^*)$ plus an atom of mass $q^*$ at $r^*/q^*$ (for $q^*=1$ the density vanishes and the law is the point mass at $r^*$). Integrating the density gives the printed CDF, and $a/(a+r^*/q^*)=q^*$, so the total mass is $1$.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Definition 4 and footnote 2, p. 8

import Mathlib

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Triangular distribution `Tri_{r*,q*}` (Definition 4).** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Definition 4, p. 8: "For any
`q* ∈ [0, 1]` and any `r* > 0`, a triangular distribution `Tri_{r*,q*}` has a cumulative distribution function
`Tri_{r*,q*}(v) = 1` for `v ≥ r*/q*`; `1 − 1/(1 + (v/r*)(1 − q*))` for `v ∈ [0, r*/q*)`", with footnote 2: "In the
case with `q* = 0`, … we view `r*/q*` as `+∞` and `v ≥ r*/q*` never holds."

`triLaw r q` is the measure with that CDF:
* for `q = 0`: density `r/(r + v)²` on `[0, ∞)` (CDF `1 − 1/(1 + v/r)`, no atom);
* for `q ≠ 0`, with `a = r/(1 − q)`: density `a/(a + v)²` on `[0, r/q)` plus an atom of mass `q` at `r/q`.
  On `[0, r/q)` the CDF is `∫_0^v a/(a+t)² dt = 1 − 1/(1 + v/a) = 1 − 1/(1 + (v/r)(1 − q))`, and the atom brings it
  to `1` at `r/q` because `a/(a + r/q) = q`.
* for `q = 1`: `a = r/0 = 0` in Lean, the density vanishes and the law is the point mass at `r`, as the printed CDF
  (which is `1 − 1/1 = 0` below `r` and `1` from `r` on) requires.

**Formalization Note.** The law is defined through its density and atom rather than through the CDF; the
computation above shows the two agree for `r > 0`, `q ∈ [0, 1]`, the paper's range (a hypothesis of every
result that uses `triLaw`). Footnote 2's `q* = 0` convention is the first branch. -/
noncomputable def triLaw (r q : ℝ) : Measure ℝ :=
  if q = 0 then
    (volume.restrict (Set.Ici (0 : ℝ))).withDensity fun v => ENNReal.ofReal (r / (r + v) ^ 2)
  else
    (volume.restrict (Set.Ico (0 : ℝ) (r / q))).withDensity
        (fun v => ENNReal.ofReal ((r / (1 - q)) / (r / (1 - q) + v) ^ 2))
      + ENNReal.ofReal q • Measure.dirac (r / q)

end AnonPricingLarge


