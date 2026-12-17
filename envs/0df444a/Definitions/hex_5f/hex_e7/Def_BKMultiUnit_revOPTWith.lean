-- Prove2me | Definitions.hex_5f.hex_e7.Def_BKMultiUnit_revOPTWith
-- name    : BKMultiUnit_revOPTWith
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:47.087483+00:00
-- url     : https://prove2.me/theorems/5fe767ea-ed56-5ca4-a4a9-6b766356d62b
-- title:
--   Revenue of the Bayesian-Optimal Mechanism with reserve $r$ (Lemma 2.1)
-- statement:
--   **Bayesian-Optimal Mechanism with reserve $r$** (Lemma 2.1, quoting Myerson 1981). Allocate one unit to each of the $m$ highest-valued buyers whose value is at least $r$. Each allocated buyer pays $\max\{r,\ (m+1)\text{-th highest value}\}$, and all other buyers pay $0$.
--
--   Its expected revenue is defined from the mechanism in value space: $\mathbb E\bigl[\min\{m,\#\{i: v_i\ge r\}\}\cdot\max\{r,V_{(m+1)}\}\bigr]$ under $F^{\otimes n}$, with $V_{(m+1)}=0$ when $n\le m$. Myerson's optimality is quoted by the paper and is not part of the definition.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma 2.1, p. 9

import Mathlib
import Definitions.hex_47.hex_d9.Def_BKMultiUnit_kthHighest

open MeasureTheory
open scoped ENNReal

namespace BKMultiUnit

open Classical in
/-- **Expected revenue of the Bayesian-Optimal Mechanism with reserve `r`** (Myerson 1981, as quoted in
Babaioff, Feng and Luo, arXiv:2602.11959v1, Lemma 2.1, p. 9 (PDF p. 9)): with `m` units and `n`
buyers, allocate one unit to each of the `m` highest-valued buyers whose value is at least `r`;
each allocated buyer pays the maximum of `r` and the `(m+1)`-th highest value; all other buyers
pay `0`.

Formalization Note. Defined from the mechanism in value space: the number of allocated buyers is
`min(m, #{i : v_i ≥ r})` and each pays `max(r, V_(m+1))` (with `V_(m+1) = 0` when `n ≤ m`); the
revenue is integrated against the product law `μ^n`. Valued in `ℝ≥0∞`. Myerson's optimality is
quoted by the paper and not part of this definition; the paper's mechanism uses a monopoly reserve
`r = r*` (`revOPT`). -/
noncomputable def revOPTWith (m n : ℕ) (μ : Measure ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ((min m (Finset.univ.filter (fun i : Fin n => r ≤ v i)).card : ℕ) : ℝ≥0∞) *
      max (ENNReal.ofReal r) (kthHighest (m + 1) v) ∂(Measure.pi fun _ : Fin n => μ)

end BKMultiUnit


