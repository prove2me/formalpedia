-- Prove2me | Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim
-- name    : SparseWinLose_TypeOneSim
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:43:50.432478+00:00
-- url     : https://prove2.me/theorems/6c05ffec-4af7-5863-89bc-6e6bb9a8d380
-- title:
--   The type one single column simulation $(A',B')$ and its translation back
-- statement:
--   Input: $n\times m$ matrices $A,B$, $K\in\{4,8\}$, and $k$ with columns $j<k$ exactly those of $A$ containing $K$ (`KColsFirst`). $A',B'$ have $2k+n$ rows and $3k+(m-k)$ columns; blocks $RB^j=\{2j,2j+1\}$, $CB^j_1=\{3j,3j+1\}$, $CB^j_2=\{3j+2\}$ ($j<k$), $RB_e=\{2k,\dots,2k+n-1\}$; column $j\ge k$ is copied to $3k+(j-k)$. With $S=\begin{psmallmatrix}2&0\\0&1\end{psmallmatrix}$, $T=\begin{psmallmatrix}0&1\\1&0\end{psmallmatrix}$ and enc entrywise $0\mapsto(0,0)$, $1\mapsto(1,0)$, $2\mapsto(0,1)$, $K\mapsto(0,K/2)$:
--   $A'$ has $S$ on $RB^j\times CB^j_1$, 1s on $RB^j\times CB^j_2$, $\mathrm{enc}(A_j)$ on $RB_e\times CB^j_1$, $A_j$ on $RB_e\times\{3k+(j-k)\}$; $B'$ has $T$ on $RB^j\times CB^j_1$, $B_j$ on $RB_e\times CB^j_2$ and on $RB_e\times\{3k+(j-k)\}$; all else 0.
--
--   Translation: $x$ = re-normalized $(x^*_{2k+i})_i$; $y$ = re-normalized $y'$ with $y'_j=y^*_{3j}$ if $j<k$ and $y^*_{3j}+y^*_{3j+1}\ge11\varepsilon$, $0$ if $j<k$ otherwise, $y^*_{3k+(j-k)}$ for $j\ge k$ (printed $y^*_{3k+j}$, a typo: the copied column sits at $3k+(j-k)$, Appendix C).
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, §6.1, pp. 14–16 (PDF 16–18), Appendix C, p. 28 (PDF 30)

import Mathlib
import Definitions.hex_83.hex_b9.Def_SparseWinLose_SimCommon

set_option autoImplicit false

namespace SparseWinLose

namespace TypeOne

open scoped BigOperators

/-- The w.l.o.g. column order of §6.1 (arXiv:2602.18380v2, p. 14 (PDF 16)): "the columns of A that
do not contain a value K come after the other columns of A, and we use k to denote the index of the
first column of A that does not contain a value K". So `k ≤ m` and column `j` contains `K` iff
`j < k`. -/
def KColsFirst {n m : ℕ} (K : ℝ) (k : ℕ) (A : Fin n → Fin m → ℝ) : Prop :=
  k ≤ m ∧ ∀ j : Fin m, (j.val < k ↔ ∃ i, A i j = K)

/-- `S = [[2, 0], [0, 1]]` (p. 14 (PDF 16)); entry `(a, b)`, `a, b < 2`. -/
def S (a b : ℕ) : ℝ := if a = 0 ∧ b = 0 then 2 else if a = 1 ∧ b = 1 then 1 else 0

/-- `T = [[0, 1], [1, 0]]` (p. 14 (PDF 16)); entry `(a, b)`, `a, b < 2`. -/
def T (a b : ℕ) : ℝ := if a ≠ b then 1 else 0

/-- **The enc function of the type one simulation** (p. 15 (PDF 17)), entrywise: an entry `a` of a
column containing `K` becomes the pair `enc(a) = (enc a 0, enc a 1)` with `0 ↦ (0, 0)`,
`1 ↦ (1, 0)`, `2 ↦ (0, 1)`, `K ↦ (0, K/2)`; read off the seven displayed cases (enc(K), enc(1,K),
enc(1,1,K), enc(2,K), enc(1,2,K), enc(2,2,K), enc(1,1,1,K)), which list each input with its non-zero
entries first.

**Formalization Note** Only the values `0, 1, 2, K` occur in the simulated columns of the inputs of
§6.1 (Definitions 5.2 and 6.1, "this definition captures all possibilities"); any other value is
mapped to `(0, 0)`. -/
noncomputable def enc (K a : ℝ) (p : ℕ) : ℝ :=
  if a = K then (if p = 1 then K / 2 else 0)
  else if a = 2 then (if p = 1 then 1 else 0)
  else if a = 1 then (if p = 0 then 1 else 0)
  else 0

/-- **`A′` of the type one single column simulation** (arXiv:2602.18380v2, §6.1, p. 15 (PDF 17),
and Appendix C, p. 28 (PDF 30)). `A` is `n × m`; `A′` has `2k + n` rows and `3k + (m − k)` columns.
Blocks, for `j < k`: `RB^j = {2j, 2j+1}`, `CB^j_1 = {3j, 3j+1}`, `CB^j_2 = {3j+2}`;
`RB_e = {2k, …, 2k+n−1}` (row `2k + i` encodes row `i` of `A`); column `j ≥ k` of `A` is copied to
column `3k + (j − k)`.
* `RB^j × CB^j_1` is `S`; `RB^j × CB^j_2` is a `2 × 1` block of 1s;
* `RB_e × CB^j_1` is `enc(A_j)`;
* `RB_e × {3k + (j − k)}` is column `A_j` (`j ≥ k`);
* all other entries are `0`. -/
noncomputable def simA {n m : ℕ} (K : ℝ) (k : ℕ) (A : Fin n → Fin m → ℝ) :
    Fin (2 * k + n) → Fin (3 * k + (m - k)) → ℝ := fun r c =>
  if r.val < 2 * k then
    (if c.val < 3 * k ∧ c.val / 3 = r.val / 2 then
      (if c.val % 3 = 2 then 1 else S (r.val % 2) (c.val % 3))
    else 0)
  else if c.val < 3 * k then
    (if c.val % 3 = 2 then 0 else enc K (getE A (r.val - 2 * k) (c.val / 3)) (c.val % 3))
  else getE A (r.val - 2 * k) (k + (c.val - 3 * k))

/-- **`B′` of the type one single column simulation** (arXiv:2602.18380v2, §6.1, p. 15 (PDF 17),
and Appendix C, p. 28 (PDF 30)). Same blocks as `simA`:
* `RB^j × CB^j_1` is `T`;
* `RB_e × CB^j_2` is column `B_j` (`j < k`);
* `RB_e × {3k + (j − k)}` is column `B_j` (`j ≥ k`);
* all other entries are `0`. -/
noncomputable def simB {n m : ℕ} (k : ℕ) (B : Fin n → Fin m → ℝ) :
    Fin (2 * k + n) → Fin (3 * k + (m - k)) → ℝ := fun r c =>
  if r.val < 2 * k then
    (if c.val < 3 * k ∧ c.val / 3 = r.val / 2 ∧ c.val % 3 ≠ 2 then T (r.val % 2) (c.val % 3)
    else 0)
  else if c.val < 3 * k then
    (if c.val % 3 = 2 then getE B (r.val - 2 * k) (c.val / 3) else 0)
  else getE B (r.val - 2 * k) (k + (c.val - 3 * k))

/-- `x′` of "Translating back" (p. 15 (PDF 17)): `x′_i = x*_{2k+i}`, the probabilities `x*` puts on
the encoding row block `RB_e`. -/
def transXpre {n : ℕ} (k : ℕ) (xs : Fin (2 * k + n) → ℝ) : Fin n → ℝ :=
  fun i => xs ⟨2 * k + i.val, by have := i.isLt; omega⟩

/-- The row strategy `x` of "Translating back" (p. 15 (PDF 17)): the re-normalization of `x′`. -/
noncomputable def transX {n : ℕ} (k : ℕ) (xs : Fin (2 * k + n) → ℝ) : Fin n → ℝ :=
  renorm (transXpre k xs)

/-- `y′` of "Translating back" (p. 16 (PDF 18)), with `P(CB^j_1) = y*_{3j} + y*_{3j+1}`:
`y′_j = y*_{3j}` if `j < k` and `P(CB^j_1) ≥ 11ε`; `0` if `j < k` and `P(CB^j_1) < 11ε`;
`y*_{3k+(j−k)}` otherwise.

**Formalization Note** Source correction (typo): the last case is printed `y*_{3k+j}`; column
`j ≥ k` of `A` sits at column `3k + (j − k)` of `A′` (Appendix C, p. 28 (PDF 30): "the block of A′
defined by RBe and column 3k + (j − k) is equal to A_j"; the displayed `A′`, p. 15), so
`y*_{3k+(j−k)}` is used. -/
noncomputable def transYpre {m : ℕ} (ε : ℝ) (k : ℕ) (ys : Fin (3 * k + (m - k)) → ℝ) : Fin m → ℝ := fun j =>
  if j.val < k then
    (if 11 * ε ≤ getV ys (3 * j.val) + getV ys (3 * j.val + 1) then getV ys (3 * j.val) else 0)
  else getV ys (3 * k + (j.val - k))

/-- The column strategy `y` of "Translating back" (p. 16 (PDF 18)): the re-normalization of `y′`. -/
noncomputable def transY {m : ℕ} (ε : ℝ) (k : ℕ) (ys : Fin (3 * k + (m - k)) → ℝ) : Fin m → ℝ :=
  renorm (transYpre ε k ys)

end TypeOne

end SparseWinLose


