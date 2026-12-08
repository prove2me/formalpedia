-- Prove2me | Definitions.hex_3d.hex_98.Def_AHU_ArithLB_LinIndepModConst
-- name    : AHU_ArithLB_LinIndepModConst
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:34.020118+00:00
-- url     : https://prove2.me/theorems/3d986e4a-1b9c-5b1f-a044-7be7eeef1a9b
-- title:
--   Linear independence modulo $F^m$, row rank modulo $F^p$ and column rank modulo $F^r$ (§12.4)
-- statement:
--   Let $F$ be a field and $a_1,\dots,a_n$ indeterminates. A vector in $F^m[a_1,\dots,a_n]$ (an $m$-vector with components in $F[a_1,\dots,a_n]$) lies in $F^m$ when every component is an element of $F$. A family $v_1,\dots,v_k$ of such vectors is **linearly independent modulo $F^m$** if for $u_1,\dots,u_k\in F$, $\sum_i u_i v_i\in F^m$ implies $u_1=\dots=u_k=0$.
--
--   For a matrix $M$ with $r$ rows and $p$ columns over $F[a_1,\dots,a_n]$, the **row rank of $M$ modulo $F^p$** is the largest number of rows of $M$ that are linearly independent modulo $F^p$, and the **column rank of $M$ modulo $F^r$** is the largest number of columns of $M$ that are linearly independent modulo $F^r$ (the row rank of $M^{\mathsf T}$).
--
--   **Formalization Note.** The rank is the supremum of the sizes of the row sets that are independent modulo $F^p$; this set of sizes contains $0$ (the empty set of rows) and is bounded by the number of rows, so the supremum is a maximum. The definitions are stated over any commutative ring $F$ and any type of indeterminates; the theorems use a field and $a_1,\dots,a_n$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §12.4, Definition (linear independence modulo F^m), p. 432, and row/column rank modulo F^p / F^r, p. 433

import Mathlib

/-!
# Linear independence modulo `F^m`; row and column rank modulo constants — AHU §12.4, pp. 432–433

Aho, Hopcroft & Ullman (1974), §12.4, Definition (p. 432, PDF 441) and the definition of the
row rank of `M` modulo `F^p` and the column rank modulo `F^r` (p. 433, PDF 442).

`F^m[a_1, …, a_n]` is the space of `m`-vectors with components in `F[a_1, …, a_n]`
(here components in `MvPolynomial τ F`); `F^m` is the subspace of vectors with components in `F`
(constant polynomials). A family `v_1, …, v_k` is *linearly independent modulo `F^m`* if for
`u_1, …, u_k ∈ F`, `∑ u_i v_i ∈ F^m` implies all `u_i = 0`.
The *row rank of `M` modulo `F^p`* is the number of linearly independent rows modulo `F^p`
(the largest size of a set of rows linearly independent modulo `F^p`); the *column rank modulo
`F^r`* is defined analogously, i.e. it is the row rank of the transpose.
-/

namespace AHU.ArithLB

open MvPolynomial

variable {τ F : Type*} [CommRing F]

/-- A vector with polynomial components lies in `F^m`: every component is an element of `F`
(a constant polynomial). -/
def IsConstVec {m : ℕ} (w : Fin m → MvPolynomial τ F) : Prop :=
  ∀ j, ∃ c : F, w j = C c

/-- The family `v` (indexed by a finite type) is linearly independent modulo `F^m` (p. 432):
for scalars `u_i ∈ F`, `∑ u_i v_i ∈ F^m` implies every `u_i = 0`. -/
def LinIndepModConst {ι : Type*} [Fintype ι] {m : ℕ} (v : ι → Fin m → MvPolynomial τ F) :
    Prop :=
  ∀ u : ι → F, IsConstVec (fun j => ∑ i, C (u i) * v i j) → ∀ i, u i = 0

/-- Row rank of `M` modulo `F^p` (p. 433): the largest number of rows of `M` that are linearly
independent modulo `F^p`. The set of admissible sizes contains `0` (the empty set of rows) and
is bounded by the number of rows, so the supremum is attained. -/
noncomputable def rowRankModConst {r p : ℕ} (M : Matrix (Fin r) (Fin p) (MvPolynomial τ F)) :
    ℕ :=
  sSup {k | ∃ s : Finset (Fin r), s.card = k ∧ LinIndepModConst (fun i : s => M i)}

/-- Column rank of `M` modulo `F^r` (p. 433): the largest number of columns of `M` that are
linearly independent modulo `F^r`, i.e. the row rank modulo `F^r` of `Mᵀ`. -/
noncomputable def colRankModConst {r p : ℕ} (M : Matrix (Fin r) (Fin p) (MvPolynomial τ F)) :
    ℕ :=
  rowRankModConst M.transpose

end AHU.ArithLB


