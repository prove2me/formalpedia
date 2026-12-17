-- Prove2me | Definitions.hex_10.hex_4a.Def_BKMultiUnit_revenueCurve
-- name    : BKMultiUnit_revenueCurve
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:48.643475+00:00
-- url     : https://prove2.me/theorems/104ae8d9-bcc1-5820-a9db-088fa3814168
-- title:
--   Revenue curve $R(q)=q\,F^{-1}(1-q)$, $R(0)=\lim_{q\to0^+}R(q)$ (Definition 2.3)
-- statement:
--   **Definition 2.3 (Revenue curve).** For a valuation distribution $F$, $R(q)\triangleq q\cdot F^{-1}(1-q)$ for $q\in(0,1]$ and $R(0)\triangleq\lim_{q\to0^+}R(q)$.
--
--   The curve takes values in $[0,\infty]$, and $R(0)$ is defined as $\limsup_{q\to0^+}R(q)$. That equals the paper's limit whenever the limit exists, which it does for every distribution with a monopoly price, since then $R$ is bounded by the monopoly revenue. Values outside $[0,1]$ are never used.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Definition 2.3, p. 11

import Mathlib
import Definitions.hex_97.hex_45.Def_BKMultiUnit_upperQuantile

open MeasureTheory
open scoped ENNReal Topology

namespace BKMultiUnit

/-- The **revenue curve** (Bulow and Roberts; Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Definition 2.3, p. 11 (PDF p. 11)):
`R(q) ≜ q · F^{-1}(1 − q)` for `q ∈ (0, 1]`, and `R(0) ≜ lim_{q → 0+} R(q)`.

Formalization Note. Valued in `ℝ≥0∞` so that `R(0)` is always defined: `R(0)` is the
`limsup_{q → 0+} R(q)` in `[0, ∞]`, which is the paper's limit whenever that limit exists (it does
for every distribution with a monopoly price, where `R` is bounded by the monopoly revenue).
For `q ∈ (0, 1]` the value is `ENNReal.ofReal (q · F^{-1}(1 − q))` (a non-negative real for a
valuation distribution). Outside `[0, 1]` the value `0` is never used. -/
noncomputable def revenueCurve (μ : Measure ℝ) (q : ℝ) : ℝ≥0∞ :=
  if 0 < q ∧ q ≤ 1 then ENNReal.ofReal (q * upperQuantile μ q)
  else if q = 0 then
    Filter.limsup (fun x : ℝ => ENNReal.ofReal (x * upperQuantile μ x)) (𝓝[>] (0 : ℝ))
  else 0

end BKMultiUnit


