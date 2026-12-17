-- Prove2me | Definitions.hex_fe.hex_15.Def_ExpAssortNest_Algorithm1
-- name    : ExpAssortNest_Algorithm1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:00:20.346053+00:00
-- url     : https://prove2.me/theorems/fe15a7e1-7dd7-5869-a409-60faacc137cb
-- title:
--   Algorithm 1 — exact nest identification with outside option
-- statement:
--   Algorithm 1 on a boost-factor table and a processing order of the design. $E\in\{0,1,\mathrm{null}\}^{n\times n}$ starts all null. For each $S$: for every ordered pair $i\neq j$ in $S$, $E[i,j]\leftarrow0$ if $\mathrm{BF}(i,S)\neq\mathrm{BF}(j,S)$, else $E[i,j]\leftarrow1$ if $\mathrm{BF}(i,S)=\mathrm{BF}(j,S)>\mathrm{BF}(0,S)$; then for $i\in\mathrm{NoBoost}=\{i\in S:\mathrm{BF}(i,S)=\mathrm{BF}(0,S)\}$ and $k\notin S$, $E[i,k],E[k,i]\leftarrow0$. Assignments overwrite. Afterwards $\mathrm{OneHopTransitivity}=\{(i,j):E[i,j]=\mathrm{null},\ \exists k\notin\{i,j\},\ E[i,k]=E[j,k]=1\}$ is set to $1$, then $\mathrm{IdentifyMissingPairs}=\{(i,j):E[i,j]=\mathrm{null},\ E[i,k]\neq1\neq E[j,k]\ \forall k\notin\{i,j\}\}$ (computed after the previous step) is set to $1$, each set computed first and applied at once; finally every null entry becomes $0$.
--
--   **Formalization Note** Entries are `Option Bool` (`none` = null). The boost factors are an argument `bf`, read only at processed assortments and alternatives in $S\cup\{0\}$. The pair loop is a simultaneous update (its assignments depend only on the boost factors); the diagonal is ignored as on p. 13.
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Algorithm 1, p. 14

import Mathlib

namespace ExpAssortNest

/-!
# Algorithm 1 (Exact Nest Identification with Outside Option)

Yu, Ma and Zhao, *Experimental Assortments for Choice Estimation and Nest Identification*,
arXiv:2602.16137v2, Algorithm 1, p. 14 (conventions on p. 13).

The algorithm sees only boost factors `BF(x, S)` for `S ∈ S` and `x ∈ S ∪ {0}`.

```
1:  E[i, j] ← null for all i, j ∈ [n]
2:  for S ∈ S do
3:    for i, j ∈ S do
4:      if BF(i, S) ≠ BF(j, S) then E[i, j] ← 0
6:      else if BF(i, S) = BF(j, S) > BF(0, S) then E[i, j] ← 1
10:   NoBoost ← {i ∈ S : BF(i, S) = BF(0, S)}
11:   E[i, k] ← 0 and E[k, i] ← 0 for all i ∈ NoBoost and all k ∉ S
13: OneHopTransitivity ← {(i, j) ∈ [n]² : E[i, j] = null, ∃ k ∉ {i, j}, E[i, k] = E[j, k] = 1}
14: E[i, j] ← 1 for all (i, j) ∈ OneHopTransitivity
15: IdentifyMissingPairs ← {(i, j) ∈ [n]² : E[i, j] = null, E[i, k] ≠ 1 ≠ E[j, k] ∀ k ∉ {i, j}}
16: E[i, j] ← 1 for all (i, j) ∈ IdentifyMissingPairs
17: E[i, j] ← 0 for all i, j ∈ [n] with E[i, j] = null
```

**Formalization Note.**
* The matrix `E ∈ {0, 1, null}^{n×n}` is `AdjMatrix n = Fin n → Fin n → Option Bool`:
  `none` is null, `some false` is 0, `some true` is 1.
* The boost-factor table is an argument `bf : Finset (Fin n) → Option (Fin n) → ℝ`
  (`bf S none = BF(0, S)`, `bf S (some i) = BF(i, S)`); the algorithm reads it only at
  assortments it processes and at alternatives in `S ∪ {0}`.
* The experiment design is processed in the order of a list `order`; assignments overwrite.
* Lines 3–9 are taken over ordered pairs `i ≠ j` (the paper ignores the diagonal, p. 13).
  Each assignment depends only on the boost factors, so the inner loop is a simultaneous
  update (`pairStep1`). Lines 10–11 are `noBoostStep`.
* `OneHopTransitivity` and `IdentifyMissingPairs` are each computed from the current matrix
  and applied simultaneously (`oneHop`, `identifyMissing`); `fillNull` is line 17.
-/

/-- An adjacency matrix with entries in `{0, 1, null}` (`some false`, `some true`, `none`). -/
abbrev AdjMatrix (n : ℕ) := Fin n → Fin n → Option Bool

/-- The all-null matrix (line 1). -/
def nullMatrix (n : ℕ) : AdjMatrix n := fun _ _ => none

/-- Lines 3–9 of Algorithm 1 for one assortment `S`. -/
noncomputable def pairStep1 {n : ℕ} (bf : Finset (Fin n) → Option (Fin n) → ℝ)
    (S : Finset (Fin n)) (E : AdjMatrix n) : AdjMatrix n := by
  classical
  exact fun i j =>
    if i ∈ S ∧ j ∈ S ∧ i ≠ j then
      (if bf S (some i) ≠ bf S (some j) then some false
       else if bf S none < bf S (some i) then some true
       else E i j)
    else E i j

/-- Lines 10–11 of Algorithm 1 for one assortment `S`: `E[i, k] ← 0` and `E[k, i] ← 0` for
`i ∈ NoBoost = {i ∈ S : BF(i, S) = BF(0, S)}` and `k ∉ S`. -/
noncomputable def noBoostStep {n : ℕ} (bf : Finset (Fin n) → Option (Fin n) → ℝ)
    (S : Finset (Fin n)) (E : AdjMatrix n) : AdjMatrix n := by
  classical
  exact fun i k =>
    if (i ∈ S ∧ bf S (some i) = bf S none ∧ k ∉ S) ∨
        (k ∈ S ∧ bf S (some k) = bf S none ∧ i ∉ S) then some false
    else E i k

/-- Lines 13–14: `OneHopTransitivity`, computed from `E` and applied simultaneously. -/
def oneHop {n : ℕ} (E : AdjMatrix n) : AdjMatrix n := by
  classical
  exact fun i j =>
    if E i j = none ∧ ∃ k, k ≠ i ∧ k ≠ j ∧ E i k = some true ∧ E j k = some true then some true
    else E i j

/-- Lines 15–16: `IdentifyMissingPairs`, computed from `E` and applied simultaneously. -/
def identifyMissing {n : ℕ} (E : AdjMatrix n) : AdjMatrix n := by
  classical
  exact fun i j =>
    if E i j = none ∧ ∀ k, k ≠ i → k ≠ j → E i k ≠ some true ∧ E j k ≠ some true then some true
    else E i j

/-- Line 17: every null entry becomes `0`. -/
def fillNull {n : ℕ} (E : AdjMatrix n) : AdjMatrix n :=
  fun i j => some ((E i j).getD false)

/-- Algorithm 1, processing the experimental assortments in the order of the list `order`. -/
noncomputable def algorithm1 {n : ℕ} (bf : Finset (Fin n) → Option (Fin n) → ℝ)
    (order : List (Finset (Fin n))) : AdjMatrix n :=
  fillNull (identifyMissing (oneHop
    (order.foldl (fun E S => noBoostStep bf S (pairStep1 bf S E)) (nullMatrix n))))

end ExpAssortNest


