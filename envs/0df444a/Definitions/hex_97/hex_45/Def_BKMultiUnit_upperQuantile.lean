-- Prove2me | Definitions.hex_97.hex_45.Def_BKMultiUnit_upperQuantile
-- name    : BKMultiUnit_upperQuantile
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:42.401721+00:00
-- url     : https://prove2.me/theorems/9745ca6c-059c-5d60-8199-0852ae02868a
-- title:
--   Value at quantile $q$: $F^{-1}(1-q)=\sup\{v : F(v)\le 1-q\}$
-- statement:
--   For a quantile $q\in(0,1]$, the value $F^{-1}(1-q)\triangleq\sup\{v : F(v)\le 1-q\}$ (Definition 2.3), with $F(v)=\Pr[x<v]$. For a valuation distribution and $q\in(0,1]$ the set is nonempty (it contains every $v\le 0$) and bounded above, so this is a genuine real supremum, and it is non-negative. Only $q\in(0,1]$ is used.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Definition 2.3, p. 11

import Mathlib
import Definitions.hex_f5.hex_ca.Def_BKMultiUnit_cdfLeft

open MeasureTheory

namespace BKMultiUnit

/-- The **value at quantile `q`**, `F^{-1}(1 − q) ≜ sup{v : F(v) ≤ 1 − q}`
(Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Definition 2.3, p. 11 (PDF p. 11)), with `F(v) = Pr[x < v]` (`cdfLeft`).

Formalization Note. Real `sSup`. It is used only at `q ∈ (0, 1]` and for a valuation
distribution (probability measure on `[0, ∞)`); there the set contains every `v ≤ 0`
(so it is nonempty) and is bounded above (because `F(v) → 1 > 1 − q`), so the `sSup` is the
paper's supremum and is `≥ 0`. The value at `q = 0` (`+∞` in the paper) is never used: the
revenue curve defines `R(0)` as a limit instead. -/
noncomputable def upperQuantile (μ : Measure ℝ) (q : ℝ) : ℝ :=
  sSup {v : ℝ | cdfLeft μ v ≤ 1 - q}

end BKMultiUnit


