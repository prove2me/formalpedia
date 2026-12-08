-- Prove2me | Definitions.hex_bd.hex_6f.Def_PairwiseQHT_TensorPower
-- name    : PairwiseQHT_TensorPower
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:26:10.107021+00:00
-- url     : https://prove2.me/theorems/bd6f38e1-7300-563d-9a85-0b50f454901b
-- title:
--   n-fold Hilbert tensor power H^{⊗n} and the operator ρ^{⊗n}, by their defining properties (p. 5)
-- statement:
--   A Hilbert space $K$ with a multilinear map $\iota:H^n\to K$, $\iota(x_1,\dots,x_n)=x_1\otimes\cdots\otimes x_n$, is the **$n$-fold Hilbert tensor power** $H^{\otimes n}$ when $\langle\iota x,\iota y\rangle=\prod_k\langle x_k,y_k\rangle$ and the elementary tensors span a dense subspace; this determines $(K,\iota)$ up to a unique unitary. A bounded operator $T$ on $K$ is $\rho^{\otimes n}$ when $T(x_1\otimes\cdots\otimes x_n)=\rho x_1\otimes\cdots\otimes\rho x_n$ for all $x$, which determines $T$. These are the objects of the $n$-copy ensemble $\{p_i,\rho_i^{\otimes n}\}$ of Eqs. (25)-(26).
--
--   **Formalization Note** Mathlib has no completed Hilbert tensor product, so `IsHilbertTensorPower ι` and `IsTensorPowerOp ι ρ T` are characterizations; the copy-number theorem quantifies over every realization, all of which are unitarily equivalent (and the PGM error is unitarily invariant).
-- source:
--   Kuan-Yi Lee, Ludovico Lami, Sharp pairwise reduction for quantum hypothesis testing, arXiv:2609.28440v1, Eqs. (25)-(26), p. 5

import Mathlib

/-!
Lee–Lami, arXiv:2609.28440v1, p. 5 (Eqs. (25)-(26)): the `n`-fold Hilbert tensor power
`H^{⊗n}` and the operator `ρ^{⊗n}` on it, by their defining properties. A Hilbert space `K` with
a multilinear map `ι : H^n → K` is the Hilbert tensor power when
`⟨ι x, ι y⟩ = Π_k ⟨x_k, y_k⟩` and the elementary tensors `ι x = x_1 ⊗ ⋯ ⊗ x_n` span a dense
subspace; this determines `(K, ι)` up to a unique unitary. The operator `T` is `ρ^{⊗n}` when
`T(x_1 ⊗ ⋯ ⊗ x_n) = ρx_1 ⊗ ⋯ ⊗ ρx_n`, which determines the bounded `T` uniquely.
-/

noncomputable section

namespace PairwiseQHT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `(K, ι)` is the `n`-fold Hilbert tensor power of `H`, `ι x = x_1 ⊗ ⋯ ⊗ x_n`. -/
def IsHilbertTensorPower {n : ℕ} (ι : MultilinearMap ℂ (fun _ : Fin n => H) K) : Prop :=
  (∀ x y : Fin n → H, inner ℂ (ι x) (ι y) = ∏ k, inner ℂ (x k) (y k)) ∧
  (Submodule.span ℂ (Set.range ι)).topologicalClosure = ⊤

/-- `T = ρ^{⊗n}` on the tensor power `(K, ι)`: `T(x_1 ⊗ ⋯ ⊗ x_n) = ρx_1 ⊗ ⋯ ⊗ ρx_n`. -/
def IsTensorPowerOp {n : ℕ} (ι : MultilinearMap ℂ (fun _ : Fin n => H) K)
    (ρ : H →L[ℂ] H) (T : K →L[ℂ] K) : Prop :=
  ∀ x : Fin n → H, T (ι x) = ι (fun k => ρ (x k))

end PairwiseQHT


