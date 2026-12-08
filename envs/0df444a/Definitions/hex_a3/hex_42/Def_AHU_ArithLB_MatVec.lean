-- Prove2me | Definitions.hex_a3.hex_42.Def_AHU_ArithLB_MatVec
-- name    : AHU_ArithLB_MatVec
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:33.933489+00:00
-- url     : https://prove2.me/theorems/a3422105-26c0-5c36-ad0d-23f12498361b
-- title:
--   The matrix–vector problems $Mx$ and $Mx+y$ over $F[a_1,\dots,a_n]$ (§12.3)
-- statement:
--   Let $F$ be a field, $\{a_1,\dots,a_n\}$ and $\{x_1,\dots,x_p\}$ disjoint sets of indeterminates, $M$ an $r\times p$ matrix with entries in $F[a_1,\dots,a_n]$ and $x=[x_1,\dots,x_p]^{\mathsf T}$. In the ring $F[a_1,\dots,a_n,x_1,\dots,x_p]$ the components of $Mx$ are $(Mx)_i=\sum_{j=1}^p M_{ij}x_j$ ($1\le i\le r$). For a vector $y$ of dimension $r$ with entries in $F[a_1,\dots,a_n]$, the components of $Mx+y$ are $(Mx)_i+y_i$.
--
--   **Formalization Note.** The indeterminates are indexed by `Fin n ⊕ Fin p` ($a_i$ = `X (Sum.inl i)`, $x_j$ = `X (Sum.inr j)`, 0-based), and an entry of $M$ is embedded in the larger ring by renaming its variables.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §12.3 (matrix formulation of problems), p. 432; conventions p. 433; Mx + y, Theorem 12.2, p. 436

import Mathlib

/-!
# The matrix formulation `Mx` (and `Mx + y`) — AHU §12.3, p. 432, and §12.5, p. 436

Aho, Hopcroft & Ullman (1974), §12.3 (p. 432, PDF 441) and the notational conventions of p. 433
(PDF 442): `F` is a field, `{a_1, …, a_n}` and `{x_1, …, x_p}` are disjoint sets of
indeterminates, `M` is an `r × p` matrix with entries in `F[a_1, …, a_n]`, and
`x = [x_1, …, x_p]ᵀ`.

The ambient polynomial ring is `F[a_1, …, a_n, x_1, …, x_p] = MvPolynomial (Fin n ⊕ Fin p) F`,
`a_i = X (Sum.inl i)`, `x_j = X (Sum.inr j)` (0-based); an entry of `M` is embedded by
`rename Sum.inl`. `matVec M` is the family of the `r` components of `Mx`; `matVecAdd M y` that of
`Mx + y` for a vector `y` with entries in `F[a_1, …, a_n]` (Theorem 12.2, p. 436).
-/

namespace AHU.ArithLB

open MvPolynomial

variable {F : Type*} [CommRing F]

/-- The components of `Mx`: `(Mx)_i = ∑_j M_{ij} x_j ∈ F[a, x]` (p. 432). -/
noncomputable def matVec {n r p : ℕ} (M : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F)) :
    Fin r → MvPolynomial (Fin n ⊕ Fin p) F :=
  fun i => ∑ j, rename Sum.inl (M i j) * X (Sum.inr j)

/-- The components of `Mx + y`, `y` a vector with entries in `F[a_1, …, a_n]` (p. 436). -/
noncomputable def matVecAdd {n r p : ℕ} (M : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F))
    (y : Fin r → MvPolynomial (Fin n) F) : Fin r → MvPolynomial (Fin n ⊕ Fin p) F :=
  fun i => matVec M i + rename Sum.inl (y i)

end AHU.ArithLB


