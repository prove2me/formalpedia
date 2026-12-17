-- Prove2me | Definitions.hex_60.hex_cc.Def_SparseWinLose_Sparsity
-- name    : SparseWinLose_Sparsity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:27:15.521495+00:00
-- url     : https://prove2.me/theorems/60cc8893-4233-52a7-a569-dcda433781ae
-- title:
--   $k$-sparse and $S$-valued matrices and bimatrix games
-- statement:
--   $\mathrm{cnt}(v,S)$ is the number of coordinates of $v$ with value in $S$. A matrix $M$ is **$k$-row-sparse** if every row has at most $k$ non-zero entries, **$k$-column-sparse** if every column has at most $k$ non-zero entries (printed "every column of $A$", a typo for $M$), and **$k$-sparse** if both. A bimatrix game $(A,B)$ is $k$-sparse if $A$ and $B$ are. $M$ is **$S$-valued** if all its entries lie in $S$; a game is $S$-valued if $A$ and $B$ are, and **win–lose** if it is $\{0,1\}$-valued.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, §3, p. 4 (PDF 6)

import Mathlib

set_option autoImplicit false

namespace SparseWinLose

/-- The number of coordinates of `v` whose value lies in `S`: the count behind "has one or two 1s",
"at most three entries from {1, 2}", "exactly two 8s" (arXiv:2602.18380v2, Definitions 5.2,
6.1–6.3, pp. 11, 14, 16, 18 (PDF 13, 16, 18, 20)) and behind "non-zero entries" (§3, p. 4 (PDF 6)).

**Formalization Note** Decidability of `v i ∈ S` is classical. -/
noncomputable def cnt {κ : Type*} [Fintype κ] (v : κ → ℝ) (S : Set ℝ) : ℕ :=
  open Classical in (Finset.univ.filter (fun i => v i ∈ S)).card

/-- **k-row-sparse** matrix (arXiv:2602.18380v2, §3 "Sparsity", p. 4 (PDF 6)): every row of `M` has
at most `k` non-zero entries. -/
def IsRowSparse {n m : ℕ} (k : ℕ) (M : Fin n → Fin m → ℝ) : Prop :=
  ∀ i, cnt (M i) {a | a ≠ 0} ≤ k

/-- **k-column-sparse** matrix (arXiv:2602.18380v2, §3 "Sparsity", p. 4 (PDF 6)): every column of
`M` has at most `k` non-zero entries.

**Formalization Note** Source correction (typo): printed "every column of A"; the definition is of
a matrix `M` ("A matrix M is called … k-column-sparse if every column of A …"), so `M` is meant. -/
def IsColSparse {n m : ℕ} (k : ℕ) (M : Fin n → Fin m → ℝ) : Prop :=
  ∀ j, cnt (fun i => M i j) {a | a ≠ 0} ≤ k

/-- **k-sparse** matrix (arXiv:2602.18380v2, §3, p. 4 (PDF 6)): both k-row-sparse and
k-column-sparse. -/
def IsSparse {n m : ℕ} (k : ℕ) (M : Fin n → Fin m → ℝ) : Prop :=
  IsRowSparse k M ∧ IsColSparse k M

/-- A **k-sparse bimatrix game** (arXiv:2602.18380v2, §3, p. 4 (PDF 6)): both payoff matrices
`A` and `B` are k-sparse. -/
def IsSparseGame {n m : ℕ} (k : ℕ) (A B : Fin n → Fin m → ℝ) : Prop :=
  IsSparse k A ∧ IsSparse k B

/-- An **S-valued** matrix: every entry lies in `S` (arXiv:2602.18380v2, §3 "Win–lose and S-valued
games", p. 4 (PDF 6)). -/
def IsValued {n m : ℕ} (S : Set ℝ) (M : Fin n → Fin m → ℝ) : Prop :=
  ∀ i j, M i j ∈ S

/-- An **S-valued bimatrix game** (arXiv:2602.18380v2, §3, p. 4 (PDF 6)): all entries of `A` and
`B` lie in `S`. A **win–lose** game is a `{0, 1}`-valued one. -/
def IsValuedGame {n m : ℕ} (S : Set ℝ) (A B : Fin n → Fin m → ℝ) : Prop :=
  IsValued S A ∧ IsValued S B

end SparseWinLose


