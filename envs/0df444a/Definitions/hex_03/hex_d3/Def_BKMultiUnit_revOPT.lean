-- Prove2me | Definitions.hex_03.hex_d3.Def_BKMultiUnit_revOPT
-- name    : BKMultiUnit_revOPT
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:47.557888+00:00
-- url     : https://prove2.me/theorems/03d3b614-9881-576d-9a6a-fa20dc6b2027
-- title:
--   Bayesian-optimal revenue $\mathrm{RevOPT}_{m:n}(F)$
-- statement:
--   $\mathrm{RevOPT}_{m:n}(F)$ is the expected revenue of the Bayesian-Optimal Mechanism of Lemma 2.1 with a monopoly reserve $r^*$. The paper does not say which monopoly reserve; for the distributions it considers, all give the same revenue. The definition is the supremum, over all monopoly reserves $r$, of the revenue of that mechanism with reserve $r$, which is that common value. In $[0,\infty]$ the supremum over an empty set is $0$, which never happens for members of $\mathcal F_{(\lambda\text{-Reg})}$.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma 2.1, p. 9; Definition 2.2, p. 10

import Mathlib
import Definitions.hex_5f.hex_e7.Def_BKMultiUnit_revOPTWith
import Definitions.hex_6a.hex_1c.Def_BKMultiUnit_IsMonopolyReserve

open MeasureTheory
open scoped ENNReal

namespace BKMultiUnit

/-- **Bayesian-optimal revenue** `RevOPT_{m:n}(F)` (Babaioff, Feng and Luo, arXiv:2602.11959v1,
Lemma 2.1, p. 9 (PDF p. 9), and Definition 2.2, p. 10): the expected revenue of the
Bayesian-Optimal Mechanism with a monopoly reserve `r* ∈ argmax_{p ≥ 0} p · (1 − F(p))`.

Formalization Note. The paper fixes "a monopoly reserve" without saying which; for the regular
distributions it considers, every monopoly reserve gives the same (optimal) revenue. The definition
takes the supremum over all monopoly reserves of `revOPTWith`, which is that common value. In
`ℝ≥0∞` the supremum over an empty set is `0`; every member of `lambdaRegClass` has a monopoly
reserve, so this value never arises there. -/
noncomputable def revOPT (m n : ℕ) (μ : Measure ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : IsMonopolyReserve μ r), revOPTWith m n μ r

end BKMultiUnit


