-- Prove2me | Definitions.hex_8e.hex_3a.Def_SparseWinLose_DualSim
-- name    : SparseWinLose_DualSim
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:43:53.04548+00:00
-- url     : https://prove2.me/theorems/8e3a9a10-75e2-595b-bbbd-a7c6012ae923
-- title:
--   The dual column simulation $(A',B')$ and its translation back
-- statement:
--   Input: $n\times m$ matrices with rows $i<k$ exactly the rows of $A$ with two 2s, at columns $2i,2i+1$ (`TwoTwosFirst`). $A',B'$ have $4k+n$ rows and $5k+(m-2k)$ columns; blocks $RB^i_1=\{4i,4i+1\}$, $RB^i_2=\{4i+2,4i+3\}$, $CB^i_1=\{5i,5i+1,5i+2\}$, $CB^i_2=\{5i+3\}$, $CB^i_3=\{5i+4\}$, $RB_e=\{4k,\dots,4k+n-1\}$; column $j\ge2k$ copied to $5k+(j-2k)$. $S=\begin{psmallmatrix}1&0&0\\0&1&1\end{psmallmatrix}$, $T_1=\begin{psmallmatrix}0&1&0\\1&0&0\end{psmallmatrix}$, $T_2=\begin{psmallmatrix}0&0&1\\1&0&0\end{psmallmatrix}$.
--   $A'$: $S$ on $RB^i_1\times CB^i_1$ and $RB^i_2\times CB^i_1$; 1s on $RB^i_1\times CB^i_2$ and $RB^i_2\times CB^i_3$; on $RB_e\times CB^i_1$, enc: a 2 of column $2i$ goes to $5i$, a 1 of column $2i$ to $5i+1$, a 1 of column $2i+1$ to $5i+2$; copied columns. $B'$: $T_1$, $T_2$ on those blocks, $B_{2i}$ on $RB_e\times CB^i_2$, $B_{2i+1}$ on $RB_e\times CB^i_3$, copied columns; all else 0.
--
--   Translation: $x$ = re-normalized $(x^*_{4k+i})_i$ (printed $x^*_{4k+(i-k)}$, a typo); $y'_j=y^*_{5\lfloor j/2\rfloor+1}$ ($j<2k$ even), $y^*_{5\lfloor j/2\rfloor+2}$ ($j<2k$ odd), $y^*_{5k+(j-2k)}$ otherwise; $y''_j=0$ if $j<2k$ and $y'_j<3\varepsilon$, else $y'_j$; $y$ = re-normalized $y''$.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, §6.2, pp. 16–18 (PDF 18–20), Appendix C, pp. 28–29 (PDF 30–31)

import Mathlib
import Definitions.hex_83.hex_b9.Def_SparseWinLose_SimCommon

set_option autoImplicit false

namespace SparseWinLose

namespace Dual

open scoped BigOperators

/-- The w.l.o.g. order of §6.2 (arXiv:2602.18380v2, p. 16 (PDF 18)): with `I` the set of rows of
`A` that contain exactly two 2s, "each row in I appears before each row not in I. We use k to
denote the first row of A that is not in I. We also assume that each row i ∈ I has its two 2s in
columns 2i and 2i + 1". So `k ≤ n`, `2k ≤ m`, row `i` contains exactly two 2s iff `i < k`, and then
`A_{i,2i} = A_{i,2i+1} = 2`. -/
def TwoTwosFirst {n m : ℕ} (k : ℕ) (A : Fin n → Fin m → ℝ) : Prop :=
  k ≤ n ∧ 2 * k ≤ m ∧ (∀ i : Fin n, (i.val < k ↔ cnt (A i) {2} = 2)) ∧
    ∀ i : Fin n, i.val < k → getE A i.val (2 * i.val) = 2 ∧ getE A i.val (2 * i.val + 1) = 2

/-- `S = [[1, 0, 0], [0, 1, 1]]` (p. 16 (PDF 18)); entry `(a, p)`, `a < 2`, `p < 3`. -/
def S (a p : ℕ) : ℝ := if a = 0 then (if p = 0 then 1 else 0) else (if p = 0 then 0 else 1)

/-- `T1 = [[0, 1, 0], [1, 0, 0]]` (p. 16 (PDF 18)). -/
def T1 (a p : ℕ) : ℝ := if (a = 0 ∧ p = 1) ∨ (a = 1 ∧ p = 0) then 1 else 0

/-- `T2 = [[0, 0, 1], [1, 0, 0]]` (p. 16 (PDF 18)). -/
def T2 (a p : ℕ) : ℝ := if (a = 0 ∧ p = 2) ∨ (a = 1 ∧ p = 0) then 1 else 0

/-- **`A′` of the dual column simulation** (arXiv:2602.18380v2, §6.2, p. 17 (PDF 19), and
Appendix C, pp. 28–29 (PDF 30–31)). `A` is `n × m`; `A′` has `4k + n` rows and `5k + (m − 2k)`
columns. Blocks, for `i < k`: `RB^i_1 = {4i, 4i+1}`, `RB^i_2 = {4i+2, 4i+3}`,
`CB^i_1 = {5i, 5i+1, 5i+2}`, `CB^i_2 = {5i+3}`, `CB^i_3 = {5i+4}`; `RB_e = {4k, …, 4k+n−1}` (row
`4k + r` encodes row `r` of `A`); column `j ≥ 2k` of `A` is copied to column `5k + (j − 2k)`.
* `RB^i_1 × CB^i_1` and `RB^i_2 × CB^i_1` are `S`; `RB^i_1 × CB^i_2` and `RB^i_2 × CB^i_3` are
  all-1 blocks;
* `RB_e × CB^i_1` is `enc(A_{2i}, A_{2i+1})`: a 2 in column `2i` (the row's pair of 2s) becomes a 2
  in column `5i`, a 1 in column `2i` a 1 in column `5i+1`, a 1 in column `2i+1` a 1 in column
  `5i+2` (the single displayed case, p. 17);
* `RB_e × {5k + (j − 2k)}` is column `A_j` (`j ≥ 2k`); all other entries are `0`.

**Formalization Note** Source correction (index typo): Appendix C says "For each row i ≥ k, the
block of A′ defined by RBe and column 5k + i is the 2k + ith column of A"; the copied objects are
the columns `j ≥ 2k` of `A` (displayed `A′`, p. 17: last block `A_{2k,…,n−1}`), placed at
`5k + (j − 2k)`. -/
noncomputable def simA {n m : ℕ} (k : ℕ) (A : Fin n → Fin m → ℝ) :
    Fin (4 * k + n) → Fin (5 * k + (m - 2 * k)) → ℝ := fun r c =>
  if r.val < 4 * k then
    (if c.val < 5 * k ∧ c.val / 5 = r.val / 4 then
      (if c.val % 5 < 3 then S (r.val % 2) (c.val % 5)
       else if c.val % 5 = 3 then (if r.val % 4 < 2 then 1 else 0)
       else (if 2 ≤ r.val % 4 then 1 else 0))
    else 0)
  else if c.val < 5 * k then
    (if c.val % 5 = 0 then (if getE A (r.val - 4 * k) (2 * (c.val / 5)) = 2 then 2 else 0)
     else if c.val % 5 = 1 then (if getE A (r.val - 4 * k) (2 * (c.val / 5)) = 1 then 1 else 0)
     else if c.val % 5 = 2 then
       (if getE A (r.val - 4 * k) (2 * (c.val / 5) + 1) = 1 then 1 else 0)
     else 0)
  else getE A (r.val - 4 * k) (2 * k + (c.val - 5 * k))

/-- **`B′` of the dual column simulation** (arXiv:2602.18380v2, §6.2, p. 17 (PDF 19), and
Appendix C, pp. 28–29 (PDF 30–31)). Same blocks as `simA`:
* `RB^i_1 × CB^i_1` is `T1`, `RB^i_2 × CB^i_1` is `T2`;
* `RB_e × CB^i_2` is column `B_{2i}`, `RB_e × CB^i_3` is column `B_{2i+1}`;
* `RB_e × {5k + (j − 2k)}` is column `B_j` (`j ≥ 2k`); all other entries are `0`. -/
noncomputable def simB {n m : ℕ} (k : ℕ) (B : Fin n → Fin m → ℝ) :
    Fin (4 * k + n) → Fin (5 * k + (m - 2 * k)) → ℝ := fun r c =>
  if r.val < 4 * k then
    (if c.val < 5 * k ∧ c.val / 5 = r.val / 4 ∧ c.val % 5 < 3 then
      (if r.val % 4 < 2 then T1 (r.val % 2) (c.val % 5) else T2 (r.val % 2) (c.val % 5))
    else 0)
  else if c.val < 5 * k then
    (if c.val % 5 = 3 then getE B (r.val - 4 * k) (2 * (c.val / 5))
     else if c.val % 5 = 4 then getE B (r.val - 4 * k) (2 * (c.val / 5) + 1)
     else 0)
  else getE B (r.val - 4 * k) (2 * k + (c.val - 5 * k))

/-- `x′` of "Translating back" (p. 17 (PDF 19)): the probabilities `x*` puts on `RB_e`,
`x′_i = x*_{4k+i}`.

**Formalization Note** Source correction (index typo): printed `x′_i = x*_{4k+(i−k)}`; the next
sentence ("the strategy x plays a re-normalized version of the strategy that x* plays over the
encoding row block RBe") and `RB_e = {4k, …, 4k+n−1}` give `x*_{4k+i}` (as `x*_{2k+i}` in the type
one simulation). -/
def transXpre {n : ℕ} (k : ℕ) (xs : Fin (4 * k + n) → ℝ) : Fin n → ℝ :=
  fun i => xs ⟨4 * k + i.val, by have := i.isLt; omega⟩

/-- The row strategy `x` (p. 17 (PDF 19)): the re-normalization of `x′`. -/
noncomputable def transX {n : ℕ} (k : ℕ) (xs : Fin (4 * k + n) → ℝ) : Fin n → ℝ :=
  renorm (transXpre k xs)

/-- `y″` of "Translating back" (p. 18 (PDF 20)): first
`y′_j = y*_{5⌊j/2⌋+1}` (`⌊j/2⌋ < k`, `j` even), `y*_{5⌊j/2⌋+2}` (`⌊j/2⌋ < k`, `j` odd),
`y*_{5k+(j−2k)}` otherwise; then `y″_j = 0` if `⌊j/2⌋ < k` and `y′_j < 3ε`, else `y″_j = y′_j`. -/
noncomputable def transYpre {m : ℕ} (ε : ℝ) (k : ℕ) (ys : Fin (5 * k + (m - 2 * k)) → ℝ) :
    Fin m → ℝ := fun j =>
  if j.val / 2 < k then
    (let y' := if j.val % 2 = 0 then getV ys (5 * (j.val / 2) + 1)
               else getV ys (5 * (j.val / 2) + 2)
     if y' < 3 * ε then 0 else y')
  else getV ys (5 * k + (j.val - 2 * k))

/-- The column strategy `y` (p. 18 (PDF 20)): the re-normalization of `y″`. -/
noncomputable def transY {m : ℕ} (ε : ℝ) (k : ℕ) (ys : Fin (5 * k + (m - 2 * k)) → ℝ) :
    Fin m → ℝ :=
  renorm (transYpre ε k ys)

end Dual

end SparseWinLose


