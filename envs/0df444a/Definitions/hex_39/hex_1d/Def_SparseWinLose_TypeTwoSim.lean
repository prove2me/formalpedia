-- Prove2me | Definitions.hex_39.hex_1d.Def_SparseWinLose_TypeTwoSim
-- name    : SparseWinLose_TypeTwoSim
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:06.287076+00:00
-- url     : https://prove2.me/theorems/391dd990-dd84-5bbd-b3fb-015792e8265f
-- title:
--   The type two single column simulation $(A',B')$ and its translation back
-- statement:
--   Input: $n\times m$ matrices with columns $j<k$ exactly those of $A$ that are not "at most three 1s and no 2s" (`NonSimpleFirst`). As the type one simulation with three-element blocks: $A',B'$ have $3k+n$ rows and $4k+(m-k)$ columns; $RB^j=\{3j,3j+1,3j+2\}$, $CB^j_1=\{4j,4j+1,4j+2\}$, $CB^j_2=\{4j+3\}$, $RB_e=\{3k,\dots\}$, column $j\ge k$ copied to $4k+(j-k)$; $S=I_3$, $T=\begin{psmallmatrix}0&1&0\\0&0&1\\1&0&0\end{psmallmatrix}$; enc: a 2 becomes $(0,1,1)$, the column's 1s in increasing row order become $(1,0,0),(1,0,0),(0,1,0),(0,0,1)$.
--
--   Translation as the type one simulation with threshold $18\varepsilon$: $y'_j=y^*_{4j}$ if $j<k$ and $y^*_{4j}+y^*_{4j+1}+y^*_{4j+2}\ge18\varepsilon$, $0$ if $j<k$ otherwise, $y^*_{4k+(j-k)}$ for $j\ge k$; $x$ = re-normalized $(x^*_{3k+i})_i$.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, §6.3, pp. 18–19 (PDF 20–21)

import Mathlib
import Definitions.hex_83.hex_b9.Def_SparseWinLose_SimCommon

set_option autoImplicit false

namespace SparseWinLose

namespace TypeTwo

open scoped BigOperators

/-- A column "that does contain at most three 1s (and no 2s)" (arXiv:2602.18380v2, §6.3, p. 18
(PDF 20)): all entries in `{0, 1}` and at most three 1s. -/
def IsSimpleCol {n : ℕ} (v : Fin n → ℝ) : Prop :=
  (∀ i, v i = 0 ∨ v i = 1) ∧ cnt v {1} ≤ 3

/-- The w.l.o.g. column order of §6.3 (p. 18 (PDF 20)): "each column that does not contain at most
three 1s (and no 2s) comes before each column that does … and we use k to denote the first column
of A that does contain at most three 1s". So `k ≤ m` and column `j` is not simple iff `j < k`. -/
def NonSimpleFirst {n m : ℕ} (k : ℕ) (A : Fin n → Fin m → ℝ) : Prop :=
  k ≤ m ∧ ∀ j : Fin m, (j.val < k ↔ ¬ IsSimpleCol (fun i => A i j))

/-- `S = I₃` (p. 18 (PDF 20)); entry `(a, p)`, `a, p < 3`. -/
def S (a p : ℕ) : ℝ := if a = p then 1 else 0

/-- `T = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]` (p. 18 (PDF 20)): `T_{a,p} = 1` iff `p = a + 1 mod 3`. -/
def T (a p : ℕ) : ℝ := if p = (a + 1) % 3 then 1 else 0

/-- **The enc function of the type two simulation** (arXiv:2602.18380v2, p. 19 (PDF 21)), for the
entry in row `r` of a simulated column `j` (one with a 2 or with four 1s), at block position
`p < 3`: a 2 becomes `(0, 1, 1)`; the 1s of the column, in increasing row order, become `(1, 0, 0)`,
`(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`; a 0 becomes `(0, 0, 0)`. Read off the five displayed cases
enc(2), enc(1,2), enc(1,1,2), enc(1,1,1,2), enc(1,1,1,1).

**Formalization Note** The displays list each input with its non-zero entries first, in increasing
order; "increasing row order" fixes which 1 of the column goes to which block column (the
displays leave the order among equal 1s open; any choice gives the same multiset of rows). -/
noncomputable def enc {n m : ℕ} (A : Fin n → Fin m → ℝ) (r j p : ℕ) : ℝ :=
  if getE A r j = 2 then (if p = 1 ∨ p = 2 then 1 else 0)
  else if getE A r j = 1 then
    (let t := open Classical in ((Finset.range r).filter (fun r' => getE A r' j = 1)).card
     let pos := if t < 2 then 0 else if t = 2 then 1 else 2
     if p = pos then 1 else 0)
  else 0

/-- **`A′` of the type two single column simulation** (arXiv:2602.18380v2, §6.3, pp. 18–19
(PDF 20–21): "the definition of the reduction is identical to the definition of a type one single
column simulation", with `S`, `T`, `enc` above and three-element blocks). `A` is `n × m`; `A′` has
`3k + n` rows and `4k + (m − k)` columns. Blocks, for `j < k`: `RB^j = {3j, 3j+1, 3j+2}`,
`CB^j_1 = {4j, 4j+1, 4j+2}`, `CB^j_2 = {4j+3}`; `RB_e = {3k, …, 3k+n−1}`; column `j ≥ k` is copied
to column `4k + (j − k)`.
* `RB^j × CB^j_1` is `S`; `RB^j × CB^j_2` is a `3 × 1` block of 1s;
* `RB_e × CB^j_1` is `enc(A_j)`; `RB_e × {4k + (j − k)}` is `A_j` (`j ≥ k`); all else `0`. -/
noncomputable def simA {n m : ℕ} (k : ℕ) (A : Fin n → Fin m → ℝ) :
    Fin (3 * k + n) → Fin (4 * k + (m - k)) → ℝ := fun r c =>
  if r.val < 3 * k then
    (if c.val < 4 * k ∧ c.val / 4 = r.val / 3 then
      (if c.val % 4 = 3 then 1 else S (r.val % 3) (c.val % 4))
    else 0)
  else if c.val < 4 * k then
    (if c.val % 4 = 3 then 0 else enc A (r.val - 3 * k) (c.val / 4) (c.val % 4))
  else getE A (r.val - 3 * k) (k + (c.val - 4 * k))

/-- **`B′` of the type two single column simulation** (§6.3, pp. 18–19 (PDF 20–21)): `T` on
`RB^j × CB^j_1`, column `B_j` on `RB_e × CB^j_2` (`j < k`), column `B_j` on
`RB_e × {4k + (j − k)}` (`j ≥ k`), all else `0`. -/
noncomputable def simB {n m : ℕ} (k : ℕ) (B : Fin n → Fin m → ℝ) :
    Fin (3 * k + n) → Fin (4 * k + (m - k)) → ℝ := fun r c =>
  if r.val < 3 * k then
    (if c.val < 4 * k ∧ c.val / 4 = r.val / 3 ∧ c.val % 4 ≠ 3 then T (r.val % 3) (c.val % 4)
    else 0)
  else if c.val < 4 * k then
    (if c.val % 4 = 3 then getE B (r.val - 3 * k) (c.val / 4) else 0)
  else getE B (r.val - 3 * k) (k + (c.val - 4 * k))

/-- `x′` of "Translating back" (p. 19 (PDF 21), "in the same way as … first type simulations"):
`x′_i = x*_{3k+i}`, the probabilities on `RB_e`. -/
def transXpre {n : ℕ} (k : ℕ) (xs : Fin (3 * k + n) → ℝ) : Fin n → ℝ :=
  fun i => xs ⟨3 * k + i.val, by have := i.isLt; omega⟩

/-- The row strategy `x`: the re-normalization of `x′`. -/
noncomputable def transX {n : ℕ} (k : ℕ) (xs : Fin (3 * k + n) → ℝ) : Fin n → ℝ :=
  renorm (transXpre k xs)

/-- `y′` of "Translating back" (p. 19 (PDF 21)): as in the type one simulation, "the only
difference is that the threshold at which a column's probability is zeroed is 18ε":
`y′_j = y*_{4j}` if `j < k` and `P(CB^j_1) = y*_{4j} + y*_{4j+1} + y*_{4j+2} ≥ 18ε`; `0` if `j < k`
and `P(CB^j_1) < 18ε`; `y*_{4k+(j−k)}` otherwise.

**Formalization Note** The type one rule takes the first column of the block (`y*_{3j}`) and the
copied column `3k + (j − k)` (corrected from the printed `3k + j`); with four-column blocks these are
`4j` and `4k + (j − k)`. -/
noncomputable def transYpre {m : ℕ} (ε : ℝ) (k : ℕ) (ys : Fin (4 * k + (m - k)) → ℝ) :
    Fin m → ℝ := fun j =>
  if j.val < k then
    (if 18 * ε ≤ getV ys (4 * j.val) + getV ys (4 * j.val + 1) + getV ys (4 * j.val + 2) then
      getV ys (4 * j.val) else 0)
  else getV ys (4 * k + (j.val - k))

/-- The column strategy `y`: the re-normalization of `y′`. -/
noncomputable def transY {m : ℕ} (ε : ℝ) (k : ℕ) (ys : Fin (4 * k + (m - k)) → ℝ) : Fin m → ℝ :=
  renorm (transYpre ε k ys)

end TypeTwo

end SparseWinLose


