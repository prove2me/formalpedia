-- Prove2me | Definitions.hex_fd.hex_35.Def_AHU_Matrix_IsUpperTriangular
-- name    : AHU_Matrix_IsUpperTriangular
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:29.311623+00:00
-- url     : https://prove2.me/theorems/fd3512bd-feed-5922-bd96-456b80130946
-- title:
--   Upper, lower and unit lower triangular matrices (§6.1, p. 229)
-- statement:
--   An $m\times n$ matrix $A$ is **upper triangular** if $A[i,j]=0$ whenever $1\le j<i\le m$, and **lower triangular** if $A[i,j]=0$ whenever $1\le i<j\le n$. A square matrix is **unit lower triangular** if it is lower triangular with $1$'s along the main diagonal (a *unit* matrix).
--
--   **Formalization Note** Rows and columns are indexed by `Fin m`, `Fin n` (numbered from $0$); the conditions compare the row and column numbers.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §6.1 (definitions of upper/lower triangular and unit matrices), p. 229

import Mathlib

/-!
Triangular and unit lower triangular matrices — Aho, Hopcroft & Ullman, *The Design and Analysis
of Computer Algorithms* (1974), §6.1, p. 229.

Matrices are indexed by `Fin m × Fin n` (the book's rows `1, …, m` and columns `1, …, n`, shifted
to start at `0`); the order on `Fin` is the order on row and column numbers.
-/

namespace AHU.Matrix

variable {α : Type*}

/-- An `m × n` matrix `A` is *upper triangular* if `A[i, j] = 0` whenever `1 ≤ j < i ≤ m`
(p. 229). -/
def IsUpperTriangular [Zero α] {m n : ℕ} (A : _root_.Matrix (Fin m) (Fin n) α) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, (j : ℕ) < (i : ℕ) → A i j = 0

/-- An `m × n` matrix `A` is *lower triangular* if `A[i, j] = 0` whenever `1 ≤ i < j ≤ n`
(p. 229). -/
def IsLowerTriangular [Zero α] {m n : ℕ} (A : _root_.Matrix (Fin m) (Fin n) α) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, (i : ℕ) < (j : ℕ) → A i j = 0

/-- A square matrix is *unit lower triangular* if it is lower triangular and a *unit* matrix,
i.e. has `1`'s along the main diagonal (p. 229). -/
def IsUnitLowerTriangular [Zero α] [One α] {m : ℕ} (A : _root_.Matrix (Fin m) (Fin m) α) :
    Prop :=
  IsLowerTriangular A ∧ ∀ i : Fin m, A i i = 1

end AHU.Matrix


