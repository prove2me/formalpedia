-- Prove2me | Definitions.hex_ee.hex_b6.Def_ExpAssortNest_Algorithm2
-- name    : ExpAssortNest_Algorithm2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:21:43.534867+00:00
-- url     : https://prove2.me/theorems/eeb64064-4b15-5038-8caf-b5ccfbb86304
-- title:
--   Algorithm 2 — exact nest identification without outside option
-- statement:
--   Algorithm 2 on a boost-factor table and a processing order of the design. First loop over all $S$: for ordered pairs $i\neq j$ in $S$, $E[i,j]\leftarrow0$ if the boost factors differ, else $E[i,j]\leftarrow1$ if $\mathrm{BF}(i,S)=\mathrm{BF}(j,S)>\min_{k\in S}\mathrm{BF}(k,S)$. Second loop over all $S$: if $E[i,j]=0$ for some distinct $i,j\in\mathrm{minBF}(S)$, set $E[i,k],E[k,i]\leftarrow0$ for all $i\in\mathrm{minBF}(S)$, $k\notin S$; else set $E[i,j]\leftarrow1$ for all $i,j\in\mathrm{minBF}(S)$. Then OneHopTransitivity, IdentifyMissingPairs and null $\to0$ as in Algorithm 1.
--
--   **Formalization Note** Both loops run over the same list `order`, the second after the first has finished; line 5's comparison with the minimum is written $\exists k\in S,\ \mathrm{BF}(k,S)<\mathrm{BF}(i,S)$.
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Algorithm 2, p. 18

import Mathlib
import Definitions.hex_fd.hex_17.Def_ExpAssortNest_BoostFactor
import Definitions.hex_fe.hex_15.Def_ExpAssortNest_Algorithm1

namespace ExpAssortNest

/-!
# Algorithm 2 (Exact Nest Identification without Outside Option)

Yu, Ma and Zhao, *Experimental Assortments for Choice Estimation and Nest Identification*,
arXiv:2602.16137v2, Algorithm 2, p. 18.

```
1:  E[i, j] ← null for all i, j ∈ [n]
2:  for S ∈ S; i, j ∈ S do
3:    if BF(i, S) ≠ BF(j, S) then E[i, j] ← 0
5:    else if BF(i, S) = BF(j, S) > min_{k ∈ S} BF(k, S) then E[i, j] ← 1
9:  for S ∈ S, minBF(S) := argmin_{k ∈ S} BF(k, S) do
10:   if E[i, j] = 0 for some i, j ∈ minBF(S) with i ≠ j then
11:     E[i, k] ← 0, E[k, i] ← 0 for all i ∈ minBF(S), k ∉ S
12:   else
13:     E[i, j] ← 1 for all i, j ∈ minBF(S)
16–20: OneHopTransitivity, IdentifyMissingPairs, null → 0, as in Algorithm 1
```

**Formalization Note.**
* Same matrix encoding and helpers as Algorithm 1 (`AdjMatrix`, `oneHop`, `identifyMissing`,
  `fillNull`); the boost-factor table is `bf : Finset (Fin n) → Fin n → ℝ`.
* The first loop (lines 2–8) runs over the whole list `order` before the second loop
  (lines 9–15) runs over the same list. Line 5's `BF(i, S) > min_{k ∈ S} BF(k, S)` is written
  `∃ k ∈ S, BF(k, S) < BF(i, S)` (equivalent, as `S` is finite and contains `i`).
* Line 10 reads the current matrix; line 13 sets all ordered pairs of `minBF(S)` (the
  diagonal included, which the paper ignores).
-/

/-- Lines 3–7 of Algorithm 2 for one assortment `S` (ordered pairs `i ≠ j` of `S`). -/
noncomputable def pairStep2 {n : ℕ} (bf : Finset (Fin n) → Fin n → ℝ)
    (S : Finset (Fin n)) (E : AdjMatrix n) : AdjMatrix n := by
  classical
  exact fun i j =>
    if i ∈ S ∧ j ∈ S ∧ i ≠ j then
      (if bf S i ≠ bf S j then some false
       else if ∃ k ∈ S, bf S k < bf S i then some true
       else E i j)
    else E i j

/-- Lines 10–14 of Algorithm 2 for one assortment `S`. -/
noncomputable def minStep2 {n : ℕ} (bf : Finset (Fin n) → Fin n → ℝ)
    (S : Finset (Fin n)) (E : AdjMatrix n) : AdjMatrix n := by
  classical
  exact
    if ∃ i ∈ minBF bf S, ∃ j ∈ minBF bf S, i ≠ j ∧ E i j = some false then
      fun i k =>
        if (i ∈ minBF bf S ∧ k ∉ S) ∨ (k ∈ minBF bf S ∧ i ∉ S) then some false else E i k
    else
      fun i j => if i ∈ minBF bf S ∧ j ∈ minBF bf S then some true else E i j

/-- Algorithm 2, processing the experimental assortments in the order of the list `order`
(both loops). -/
noncomputable def algorithm2 {n : ℕ} (bf : Finset (Fin n) → Fin n → ℝ)
    (order : List (Finset (Fin n))) : AdjMatrix n :=
  fillNull (identifyMissing (oneHop
    (order.foldl (fun E S => minStep2 bf S E)
      (order.foldl (fun E S => pairStep2 bf S E) (nullMatrix n)))))

end ExpAssortNest


