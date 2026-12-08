-- Prove2me | Definitions.hex_b2.hex_4c.Def_AHU_Arith_Rmat
-- name    : AHU_Arith_Rmat
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:36.915899+00:00
-- url     : https://prove2.me/theorems/b24cbbac-423a-5ab4-8aec-50dc33076f95
-- title:
--   The matrices R_ij of a remainder sequence (§8.8 Definition)
-- statement:
--   For the remainder sequence $a_0,\dots,a_k$ of $(a_0,a_1)$ with quotients $q_i=\lfloor a_{i-1}/a_i\rfloor$ ($1\le i\le k$): $R_{ii}=\begin{bmatrix}1&0\\0&1\end{bmatrix}$ and, for $j>i$, $R_{ij}=\begin{bmatrix}0&1\\1&-q_j\end{bmatrix}\cdots\begin{bmatrix}0&1\\1&-q_{i+1}\end{bmatrix}$.
--
--   **Formalization Note** Over an arbitrary Euclidean domain (integers in §8.8, polynomials in §8.9). `Rmat a₀ a₁ i j` is defined recursively by $R_{i,j}=E(q_j)R_{i,j-1}$ for $j>i$ and $R_{ij}=I$ for $j\le i$; the book uses only $i\le j\le k$. `elemMat q` is $\begin{bmatrix}0&1\\1&-q\end{bmatrix}$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §8.8, Definition, p. 302

import Mathlib
import Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq

/-!
The matrices `R_ij` of a remainder sequence — Aho, Hopcroft & Ullman, *The Design and Analysis of
Computer Algorithms* (1974), §8.8, Definition, p. 302.

Let `a₀, a₁, …, a_k` be the remainder sequence of `(a₀, a₁)` and `q_i = ⌊a_{i−1}/a_i⌋` for
`1 ≤ i ≤ k`.  For `0 ≤ i ≤ j ≤ k`:
1. `R_ii = [1 0; 0 1]`;
2. if `j > i`, `R_ij = [0 1; 1 −q_j] * [0 1; 1 −q_{j−1}] * ⋯ * [0 1; 1 −q_{i+1}]`.

Defined over an arbitrary Euclidean domain (integers in §8.8, polynomials over a field in §8.9).
Convention: `R_ij = 1` also for `j < i` (the book defines `R_ij` only for `i ≤ j`); for `j > k`
the formula is evaluated with the Euclidean quotient of the (zero) terms, a value the book never
uses.
-/

namespace AHU.Arith

variable {R : Type*} [EuclideanDomain R]

/-- The elementary matrix `[0 1; 1 −q]` (p. 302). -/
def elemMat (q : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, -q]

/-- `R^{(a₀,a₁)}_{ij}` (p. 302): `R_ij = I` for `j ≤ i`, and
`R_ij = [0 1; 1 −q_j] * R_{i,j−1}` for `j > i`, where `q_j = ⌊a_{j−1}/a_j⌋` is the `j`-th
quotient of the remainder sequence of `(a₀, a₁)`. -/
noncomputable def Rmat (a₀ a₁ : R) (i : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => 1
  | (j + 1) =>
    if j + 1 ≤ i then 1
    else elemMat (remSeq a₀ a₁ j / remSeq a₀ a₁ (j + 1)) * Rmat a₀ a₁ i j

end AHU.Arith


