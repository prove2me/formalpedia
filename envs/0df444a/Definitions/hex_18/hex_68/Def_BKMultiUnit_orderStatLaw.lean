-- Prove2me | Definitions.hex_18.hex_68.Def_BKMultiUnit_orderStatLaw
-- name    : BKMultiUnit_orderStatLaw
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:05.53885+00:00
-- url     : https://prove2.me/theorems/18684e42-5ba7-5b08-88df-eaa9ad091ff2
-- title:
--   Law $\eta_{m:N}(q)\,dq$ of a uniform order statistic, with the convention $\eta_{m:N}=\delta_1$ for $m>N$
-- statement:
--   The measure on quantiles against which the paper integrates $\eta_{m:N}(q)\,dq$ (Section 4.3, proof of Lemma 4.4):
--   - for $m\le N$, Lebesgue measure on $[0,1]$ with density $\eta_{m:N}$;
--   - for $m>N$, the Dirac mass $\delta_1$ at $1$ (the proof of Lemma 4.4: "When $m\ge n$, let $\eta_{m:n-1}(q)=\delta_1(q)$").
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Section 4.3 and proof of Lemma 4.4, p. 19

import Mathlib
import Definitions.hex_26.hex_d3.Def_BKMultiUnit_orderStatDensity

open MeasureTheory

namespace BKMultiUnit

/-- The **law of the `m`-th smallest of `N` i.i.d. `U[0, 1]` samples**, with the convention of the
proof of Lemma 4.4 (Babaioff, Feng and Luo, arXiv:2602.11959v1, Section 4.3, p. 19 (PDF p. 19)):
the measure `η_{m:N}(q) dq` on `[0, 1]` when `m ≤ N`, and "when `m ≥ n`, let `η_{m:n−1}(q) = δ_1(q)`",
i.e. the Dirac mass at `1` when `m > N`.

Formalization Note. `∫ g(q) η_{m:N}(q) dq` in the paper is `∫⁻ q, g q ∂(orderStatLaw m N)`. For
`m ≤ N` this is Lebesgue measure on `[0, 1]` with density `ENNReal.ofReal (orderStatDensity m N q)`
(the density is non-negative on `[0, 1]`). -/
noncomputable def orderStatLaw (m N : ℕ) : Measure ℝ :=
  if m ≤ N then
    (volume.restrict (Set.Icc 0 1)).withDensity (fun q => ENNReal.ofReal (orderStatDensity m N q))
  else Measure.dirac 1

end BKMultiUnit


