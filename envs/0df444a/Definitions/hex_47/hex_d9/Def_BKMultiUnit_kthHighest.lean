-- Prove2me | Definitions.hex_47.hex_d9.Def_BKMultiUnit_kthHighest
-- name    : BKMultiUnit_kthHighest
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:15.450306+00:00
-- url     : https://prove2.me/theorems/47d97b33-64ce-5bbb-8852-973f7f90c7a9
-- title:
--   The $k$-th highest value of a bid profile
-- statement:
--   The **$k$-th highest value** of a profile $v=(v_1,\dots,v_N)$, used for the price "the $(m+1)$-highest value" (Definition 2.1, Lemma 2.1). Ties are counted with multiplicity: it is the $k$-th entry of the profile sorted in decreasing order, i.e. the largest $v_i$ such that at least $k$ buyers have a value $\ge v_i$. When $k>N$ there is no $k$-th value and the result is $0$, the convention that the VCG price is $0$ when there is no $(m+1)$-th buyer. The value is taken in $[0,\infty]$.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Definition 2.1, p. 10; Lemma 2.1, p. 9

import Mathlib

open scoped ENNReal

namespace BKMultiUnit

open Classical in
/-- The **`k`-th highest value** of a value profile `v = (v_1, …, v_N)` (Babaioff, Feng and Luo,
arXiv:2602.11959v1, Definition 2.1 and Lemma 2.1, pp. 9–10 (PDF pp. 9–10): the price
"the `(m+1)`-highest value").

Formalization Note. Ties are counted with multiplicity: the value is the largest `v_i` such that at
least `k` buyers have a value `≥ v_i`, i.e. the `k`-th entry of the profile sorted in decreasing
order. It is valued in `ℝ≥0∞` (through `ENNReal.ofReal`; values are non-negative almost surely).
When `k > N` there is no `k`-th value and the result is `0` (empty supremum): this is the
convention that the VCG price is `0` when there is no `(m+1)`-th buyer. -/
noncomputable def kthHighest {N : ℕ} (k : ℕ) (v : Fin N → ℝ) : ℝ≥0∞ :=
  (Finset.univ.filter (fun i => k ≤ (Finset.univ.filter (fun j => v i ≤ v j)).card)).sup
    (fun i => ENNReal.ofReal (v i))

end BKMultiUnit


