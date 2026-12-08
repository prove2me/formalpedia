-- Prove2me | Definitions.hex_ed.hex_58.Def_PhotonicLXEB_youngProj
-- name    : PhotonicLXEB_youngProj
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:54.395309+00:00
-- url     : https://prove2.me/theorems/ed586995-9df9-5861-9e63-22559ec28aef
-- title:
--   The projector $\mathbb P_k$ onto the $\mathbb S_{(2n-k,k)}(\mathbb C^m)$ component of $\mathrm{Sym}^n(\mathbb C^m)^{\otimes2}$
-- statement:
--   Let $N=2n$, $\lambda_k=(N-k,k)$, $0\le k\le n$. The reference tableau $\mu_0$ has row 1 $=\{1,\dots,N-k\}$ and row 2 $=\{N-k+1,\dots,N\}$; $R_{\mu_0}$ (row group) and $C_{\mu_0}$ (column group) as in (A5). The Young symmetrizer $\hat Y_{\mu_0}=\rho(A_{\mu_0}B_{\mu_0})$, $A=\sum_{\tau\in R}\tau$, $B=\sum_{\pi\in C}\operatorname{sgn}(\pi)\pi$, acts on $(\mathbb C^m)^{\otimes N}$ by the factor permutations (A7). The tableaux of shape $\lambda_k$ are $\sigma\cdot\mu_0$ with symmetrizers $\rho(\sigma)\hat Y_{\mu_0}\rho(\sigma)^{-1}$; the span of their images is the $\lambda_k$-isotypic component $V_{\lambda_k}$ of $(\mathbb C^m)^{\otimes N}$ ((A3)).
--
--   $\mathbb P_k$ is the orthogonal projector onto $(\mathrm{Sym}^n\otimes\mathrm{Sym}^n)\cap V_{\lambda_k}$, i.e. onto the summand $\mathbb S_{(2n-k,k)}(\mathbb C^m)$ of the multiplicity-free decomposition (20). It is written as a matrix on $(\mathbb C^m)^{\otimes2n}$ (vanishing off $\mathrm{Sym}^n\otimes\mathrm{Sym}^n$); for $m=1$, $k\ge1$ it is $0$ ($\dim\mathbb S_{(2n-k,k)}(\mathbb C^1)=0$).
--
--   **Formalization Note** $\mathbb P_k$ is defined from Young symmetrizers as in Appendix A, not by the expansion (22), which is Lemma 1. $\operatorname{Tr}\mathbb P_k$ is the trace of this matrix (the dimension (26) is not used as a definition).
-- source:
--   arXiv:2604.15258v2, Eqs. (20)-(21), p. 10; Appendix A, Eqs. (A1)-(A7), pp. 25-26

import Mathlib
import Definitions.hex_ce.hex_0c.Def_PhotonicLXEB_bswap

namespace PhotonicLXEB

/-!
# The projector `P_k` onto the `S_{(2n−k,k)}(ℂ^m)` component of `Sym^n(ℂ^m)^{⊗2}`

Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Eqs. (20)–(21), p. 10;
Appendix A, Eqs. (A1)–(A5), (A7), pp. 25–26.

`Sym^n(ℂ^m) ⊗ Sym^n(ℂ^m) ≅ ⊕_{k=0}^{n} S_{(2n−k,k)}(ℂ^m)` (Eq. (20), Pieri rule), multiplicity
free, and `P_k` is the orthogonal projector onto the summand `S_{(2n−k,k)}(ℂ^m)`. This file defines
it from Young symmetrizers as in Appendix A (not by the expansion (22), which is Lemma 1):

* `N = 2n`, shape `λ_k = (N − k, k)` with `k ≤ n` (so `N − k ≥ k`). The reference tableau `μ₀`
  fills row 1 with factors `0, …, N − k − 1` and row 2 with `N − k, …, N − 1`; box `a` of row 2
  sits under box `a − (N − k)` of row 1, so the column index of factor `a` is `colIdx N k a`.
* `rowGroup N k = R_{μ₀} ≅ S_{N−k} × S_k` (permutations preserving both rows) and
  `colGroup N k = C_{μ₀} ≅ S_2^{×k}` (permutations preserving every column) (A5).
* `youngSym m N k = Ŷ_{μ₀} = ρ(A_{μ₀} B_{μ₀})` with `A = Σ_{τ∈R} τ`, `B = Σ_{π∈C} sgn(π) π`
  (Eqs. (A4)–(A5)), acting on `(ℂ^m)^{⊗N}` through the factor permutations `ρ` of (A7) (`permOp`).
* The Young symmetrizer of the tableau `σ·μ₀` is `ρ(σ) Ŷ_{μ₀} ρ(σ)⁻¹`; `isotypic m N k` is the span
  of the images `Im(Ŷ_μ)` over all tableaux `μ` of shape `λ_k` (Eq. (A3) for every tableau), i.e.
  the `λ_k`-isotypic component of `(ℂ^m)^{⊗N}` (Schur–Weyl duality).
* `symSym m n = Sym^n(ℂ^m) ⊗ Sym^n(ℂ^m)`, the range of `P_sym^{⊗2}`.
* `youngProj m n k = P_k`, the orthogonal projector of `(ℂ^m)^{⊗2n}` onto
  `(Sym^n ⊗ Sym^n) ∩ isotypic`, which is the `S_{(2n−k,k)}(ℂ^m)` summand of (20) (the decomposition
  is multiplicity free). It is written as a matrix and vanishes outside `Sym^n(ℂ^m)^{⊗2}`; for
  `m = 1` and `k ≥ 1` it is `0` (the column antisymmetrizer kills `(ℂ¹)^{⊗N}`), matching
  `dim S_{(2n−k,k)}(ℂ¹) = 0`. `Tr P_k` is `Matrix.trace (youngProj m n k)`.
-/

open Matrix

/-- The column of tensor factor `a` in the reference tableau of shape `(N − k, k)`. -/
def colIdx (N k : ℕ) (a : Fin N) : ℕ := if (a : ℕ) < N - k then a else a - (N - k)

/-- `R_{μ₀}`: permutations of `Fin N` preserving the two rows `{0,…,N−k−1}`, `{N−k,…,N−1}`. -/
def rowGroup (N k : ℕ) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun σ => ∀ a : Fin N, ((σ a : ℕ) < N - k ↔ (a : ℕ) < N - k)

/-- `C_{μ₀}`: permutations of `Fin N` preserving every column of the reference tableau. -/
def colGroup (N k : ℕ) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun σ => ∀ a : Fin N, colIdx N k (σ a) = colIdx N k a

/-- The Young symmetrizer `Ŷ_{μ₀} = ρ(A_{μ₀} B_{μ₀})` on `(ℂ^m)^{⊗N}`, `A = Σ_{R} τ`,
`B = Σ_{C} sgn(π) π` (Eqs. (A4)–(A5)). -/
noncomputable def youngSym (m N k : ℕ) : Op m N :=
  (∑ τ ∈ rowGroup N k, permOp τ) *
    (∑ π ∈ colGroup N k, ((Equiv.Perm.sign π : ℤ) : ℂ) • permOp π)

/-- The span of `Im(Ŷ_μ)` over all tableaux `μ = σ·μ₀` of shape `(N − k, k)`: the isotypic
component of `(ℂ^m)^{⊗N}` of that shape (Eq. (A3)). -/
noncomputable def isotypic (m N k : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Tup m N)) :=
  ⨆ σ : Equiv.Perm (Fin N),
    LinearMap.range (Matrix.toEuclideanLin (permOp σ * youngSym m N k * permOp σ⁻¹))

/-- `Sym^n(ℂ^m) ⊗ Sym^n(ℂ^m) ⊂ (ℂ^m)^{⊗2n}`, the range of `P_sym^{⊗2}`. -/
noncomputable def symSym (m n : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Tup m (2 * n))) :=
  LinearMap.range (Matrix.toEuclideanLin (otimes (symProj m n) (symProj m n)))

/-- `P_k`: the orthogonal projector onto the `S_{(2n−k,k)}(ℂ^m)` component
`(Sym^n ⊗ Sym^n) ∩ isotypic(2n − k, k)` of `Sym^n(ℂ^m)^{⊗2}` (Eqs. (20)–(21)), as a matrix on
`(ℂ^m)^{⊗2n}`. -/
noncomputable def youngProj (m n k : ℕ) : Op m (2 * n) :=
  Matrix.toEuclideanLin.symm
    ((symSym m n ⊓ isotypic m (2 * n) k).starProjection :
      EuclideanSpace ℂ (Tup m (2 * n)) →ₗ[ℂ] EuclideanSpace ℂ (Tup m (2 * n)))

end PhotonicLXEB


