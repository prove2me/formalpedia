-- Prove2me | Definitions.hex_83.hex_b9.Def_SparseWinLose_SimCommon
-- name    : SparseWinLose_SimCommon
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:36:13.772641+00:00
-- url     : https://prove2.me/theorems/83b9f4ba-4f08-5ebf-89be-cdeba7779e42
-- title:
--   Matrix access, re-normalization, and "differs only by adding rows and columns"
-- statement:
--   - `getE M i j`, `getV v i`: entries addressed by natural numbers ($0$ outside), used to write the block constructions with the paper's index arithmetic.
--   - **Re-normalization** $v'_i=v_i/\sum_j v_j$ (p. 15); the theorems state that the sum is positive ("well-defined").
--   - **`ExtendsBy P B B'`**: there are strictly increasing maps of the rows and of the columns of $B$ into those of $B'$ on which $B'$ agrees with $B$; every other row and column of $B'$ is $\{0,1\}$-valued with a number of 1s satisfying $P$. This is the shape of Lemmas 6, 9, 11, stated on $B$, $B'$ rather than their transposes.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, §6.1, p. 15 (PDF 17); Lemmas 6, 9, 11, pp. 16, 18, 19 (PDF 18, 20, 21)

import Mathlib
import Definitions.hex_60.hex_cc.Def_SparseWinLose_Sparsity

set_option autoImplicit false

namespace SparseWinLose

open scoped BigOperators

/-- Entry `(i, j)` of an `n × m` matrix addressed by natural numbers (`0` outside the matrix);
used to write the block constructions of Section 6 with the paper's index arithmetic. -/
def getE {n m : ℕ} (M : Fin n → Fin m → ℝ) (i j : ℕ) : ℝ :=
  if h : i < n ∧ j < m then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- Coordinate `i` of a vector addressed by a natural number (`0` outside the vector). -/
def getV {N : ℕ} (v : Fin N → ℝ) (i : ℕ) : ℝ :=
  if h : i < N then v ⟨i, h⟩ else 0

/-- The **re-normalization** of `v` (arXiv:2602.18380v2, §6.1 "Translating back", p. 15
(PDF 17)): `v′_i = v_i / ∑_j v_j`. "Clearly the re-normalization operation requires that
`∑_j v_j ≠ 0`": the theorems state that the sum is positive ("well-defined"); Lean's `/ 0 = 0`
is never used. -/
noncomputable def renorm {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun i => v i / ∑ j, v j

/-- **`B′` differs from `B` only by adding rows and columns whose number of 1s satisfies `P`**
(the shape of Lemmas 6, 9 and 11, arXiv:2602.18380v2, pp. 16, 18, 19 (PDF 18, 20, 21), stated for
`B` and `B′` instead of their transposes). There are strictly increasing maps `ρ` (rows of `B` into
rows of `B′`) and `γ` (columns into columns) such that `B′ (ρ i) (γ j) = B i j`; every row of `B′`
outside the range of `ρ` and every column outside the range of `γ` has all entries in `{0, 1}` and
a number of 1s satisfying `P`.

**Formalization Note** Adding rows and columns to `Bᵀ` is adding columns and rows to `B`, so the
predicate is written on `B` and `B′`. An added line meets the old lines in zeros or ones, all
counted by `P`. -/
def ExtendsBy {n m n' m' : ℕ} (P : ℕ → Prop) (B : Fin n → Fin m → ℝ)
    (B' : Fin n' → Fin m' → ℝ) : Prop :=
  ∃ (ρ : Fin n → Fin n') (γ : Fin m → Fin m'), StrictMono ρ ∧ StrictMono γ ∧
    (∀ i j, B' (ρ i) (γ j) = B i j) ∧
    (∀ r, r ∉ Set.range ρ → (∀ c, B' r c = 0 ∨ B' r c = 1) ∧ P (cnt (B' r) {1})) ∧
    (∀ c, c ∉ Set.range γ → (∀ r, B' r c = 0 ∨ B' r c = 1) ∧ P (cnt (fun r => B' r c) {1}))

end SparseWinLose


