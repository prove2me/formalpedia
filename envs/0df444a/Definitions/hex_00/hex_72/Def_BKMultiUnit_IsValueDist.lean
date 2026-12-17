-- Prove2me | Definitions.hex_00.hex_72.Def_BKMultiUnit_IsValueDist
-- name    : BKMultiUnit_IsValueDist
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:16:55.557653+00:00
-- url     : https://prove2.me/theorems/0072ac98-7140-5938-b900-680f1402dc9e
-- title:
--   Valuation distribution: a probability measure on $[0,\infty)$
-- statement:
--   A **valuation distribution** (Section 2, *Model*): buyers' values are drawn i.i.d. from a distribution $F$ supported on the non-negative numbers. Formally, a Borel probability measure $\mu$ on $\mathbb R$ with $\mu((-\infty,0))=0$.
--
--   The paper additionally assumes that $F$ has a density; that assumption is deliberately not part of this definition, because the paper's own worst-case distributions (Definitions 3.1 and 4.1) have an atom and are asserted to belong to the distribution classes. The monopoly-price assumption is part of the class $\mathcal F_{(\lambda\text{-Reg})}$.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Section 2 (Model), p. 8

import Mathlib

open MeasureTheory

namespace BKMultiUnit

/-- **Valuation distribution** (Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Section 2 "Model", p. 8 (PDF p. 8)): buyers' values are
i.i.d. draws from a publicly known distribution `F` supported on non-negative numbers.

Formalization Note. A valuation distribution is a Borel probability measure `μ` on `ℝ` with
`μ (−∞, 0) = 0`. The paper also assumes a density (p. 8); that assumption is deliberately **not**
part of this definition, because the paper's own worst-case distributions (Definitions 3.1, 4.1)
carry an atom and are asserted to belong to the distribution classes (pp. 12, 15). The paper's
monopoly-price assumption is part of the class `lambdaRegClass`, not of this definition. -/
def IsValueDist (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0

end BKMultiUnit


