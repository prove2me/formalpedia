-- Prove2me | Definitions.hex_63.hex_08.Def_CCProphetSec_Achieves
-- name    : CCProphetSec_Achieves
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:21.755566+00:00
-- url     : https://prove2.me/theorems/6308d293-f9ec-554b-99cc-d88f5e45584e
-- title:
--   k copies give a (1 − ε)-approximation with a class
-- statement:
--   `Achieves C ε k`: for every instance ($n\in\mathbb N$, probability laws $F_1,\dots,F_n$ on $[0,\infty)$) there is an algorithm $D\in C$ on $k$ copies with
--   $$\mathbb E[\mathrm{ALG}_D]\ \ge\ (1-\varepsilon)\,\mathbb E[\mathrm{OPT}],$$
--   compared in $[0,\infty]$.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Definition 2.1, pp. 6–7

import Mathlib
import Definitions.hex_34.hex_2b.Def_CCProphetSec_AlgClass
import Definitions.hex_36.hex_ca.Def_CCProphetSec_value
import Definitions.hex_0b.hex_87.Def_CCProphetSec_expectedOpt

open MeasureTheory
open scoped NNReal ENNReal

namespace CCProphetSec

/-- **`k` copies suffice for a `(1 − ε)`-approximation with class `C`.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Definition 2.1, pp. 6–7 (PDF 6–7): "… such that for every `F ∈ Δ*`, there exists an algorithm
`ALG ∈ C` such that `E[ALG(V⃗, t⃗)] ≥ (1 − ε) · E[OPT]`."

`Achieves C ε k`: for every instance (every `n` and probability laws `F 0, …, F (n-1)` on the
non-negative reals) some algorithm of `C` on `k` copies has `E[ALG] ≥ (1 − ε)·E[OPT]`.

**Formalization Note.**
* `Δ* = ⋃_n Δ^n` is encoded by quantifying over every `n : ℕ` and every family of probability
  measures on `ℝ≥0` (no continuity, bounded-support or finite-mean condition). The case `n = 0`
  (where `E[OPT] = 0`) holds for every nonempty class and changes nothing.
* The comparison is in `[0, ∞]` with the factor `ENNReal.ofReal (1 − ε)`; the theorems use
  `ε ∈ (0, ε₀]` with `ε₀` small, where `1 − ε > 0`. -/
def Achieves (C : AlgClass) (ε : ℝ) (k : ℕ) : Prop :=
  ∀ (n : ℕ) (F : Fin n → Measure ℝ≥0), (∀ i, IsProbabilityMeasure (F i)) →
    ∃ D : Rule n k, C n k F D ∧ ENNReal.ofReal (1 - ε) * expectedOpt F ≤ value n k F D

end CCProphetSec


