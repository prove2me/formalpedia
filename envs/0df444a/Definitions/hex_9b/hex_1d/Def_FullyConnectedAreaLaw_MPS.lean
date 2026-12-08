-- Prove2me | Definitions.hex_9b.hex_1d.Def_FullyConnectedAreaLaw_MPS
-- name    : FullyConnectedAreaLaw_MPS
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:24:23.087717+00:00
-- url     : https://prove2.me/theorems/9b1d37cd-897b-5c71-864d-6df1acccb69f
-- title:
--   Open-boundary matrix product states of bond dimension at most D in a given site order
-- statement:
--   For an arrangement $\sigma$ of the sites in a one-dimensional order, $\psi$ is an open-boundary MPS of bond dimension at most $D$ if $\psi(x)=A^{[1]}_{x_{\sigma(1)}}\cdots A^{[n]}_{x_{\sigma(n)}}$ with $A^{[j]}_s\in\mathbb C^{D_{j-1}\times D_j}$, $D_0=D_n=1$, $D_j\le D$.
--
--   **Formalization Note** Equivalently (zero-padding the tensors and absorbing the first row and last column into boundary vectors): $\psi(x)=l^{\mathsf T}A^{[1]}_{x_{\sigma(1)}}\cdots A^{[n]}_{x_{\sigma(n)}}r$ with $D\times D$ matrices and $l,r\in\mathbb C^D$; this form is the definition.
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Eq. (11), main text p. 4 (PDF 4)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

/-!
# Open-boundary matrix product states of bond dimension at most `D` in a given site order

D. Kim and T. Kuwahara, arXiv:2411.02140v3, main text p. 4 (PDF 4), Eq. (11).

**Formalization Note.** The sites are arranged in a one-dimensional order `σ : Fin n ≃ Λ`
(position `j` holds site `σ j`). A vector `ψ` is an open-boundary MPS of bond dimension at most
`D` in this order if `ψ(x) = A^{[1]}_{x_{σ(1)}} ⋯ A^{[n]}_{x_{σ(n)}}` with
`A^{[j]}_s ∈ ℂ^{D_{j−1} × D_j}`, `D₀ = Dₙ = 1`, `D_j ≤ D`. Equivalently (zero padding of the
tensors to `D × D` and absorbing the boundary row and column into boundary vectors), there are
`D × D` matrices `A^{[j]}_s` and vectors `l, r ∈ ℂ^D` with
`ψ(x) = lᵀ A^{[1]}_{x_{σ(1)}} ⋯ A^{[n]}_{x_{σ(n)}} r`; this padded form is the definition below.
-/

open Classical

/-- `ψ` is an open-boundary matrix product state of bond dimension at most `D` in the site order
`σ`: `ψ(x) = lᵀ A^{[1]}_{x_{σ(1)}} ⋯ A^{[n]}_{x_{σ(n)}} r` with `D × D` matrices. -/
def IsMPSInOrder {n d : ℕ} (σ : Fin n ≃ Fin n) (D : ℕ) (ψ : Vec n d) : Prop :=
  ∃ (A : Fin n → Fin d → Matrix (Fin D) (Fin D) ℂ) (l r : Fin D → ℂ),
    ∀ x : Cfg n d, ψ x = l ⬝ᵥ ((List.ofFn fun j : Fin n => A j (x (σ j))).prod *ᵥ r)

end FullyConnectedAreaLaw


