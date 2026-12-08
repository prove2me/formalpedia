-- Prove2me | Definitions.hex_f8.hex_d5.Def_QCMILowerBound_hsDual
-- name    : QCMILowerBound_hsDual
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:04.818278+00:00
-- url     : https://prove2.me/theorems/f8d57901-ca0e-518f-a6fa-631c518bde49
-- title:
--   Hilbert–Schmidt dual $\Phi^*$ of a linear map on matrices
-- statement:
--   For a linear map $\Phi:M_\iota(\mathbb C)\to M_\kappa(\mathbb C)$, its dual $\Phi^*:M_\kappa(\mathbb C)\to M_\iota(\mathbb C)$ has entries $\Phi^*(X)_{ij}=\operatorname{Tr}\big(X\,\Phi(|j\rangle\langle i|)\big)$. It is the unique map with $\operatorname{Tr}(\Phi^*(X)Y)=\operatorname{Tr}(X\Phi(Y))$ for all $X,Y$ (p. 3); for a channel $\Phi(\rho)=\sum_\mu K_\mu\rho K_\mu^\dagger$ it is $\Phi^*(X)=\sum_\mu K_\mu^\dagger XK_\mu$.
--
--   **Formalization Note** The paper calls $\Phi^*$ the dual with respect to the Hilbert–Schmidt inner product. For a Hermiticity-preserving $\Phi$ (every channel) the bilinear dual above coincides with the adjoint for $\langle A,B\rangle=\operatorname{Tr}(A^\dagger B)$.
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Section 1 (p. 3), Theorem 2.3 (p. 6)

import Mathlib

open scoped Matrix

noncomputable section

namespace QCMILowerBound

/-!
# The Hilbert-Schmidt dual `Φ*` of a linear map on matrices

L. Zhang, J. Wu, arXiv:1403.1424v2, Section 1 (p. 3) and Theorem 2.3 (p. 6): `Φ*` is the dual of
`Φ` with respect to the Hilbert-Schmidt pairing, `Tr(Φ*(X) Y) = Tr(X Φ(Y))` for all `X`, `Y`.
-/

/-- The dual `Φ*` of a linear map `Φ : M_ι(ℂ) → M_κ(ℂ)`, given by its matrix entries
`Φ*(X)_{ij} = Tr(X Φ(|j⟩⟨i|))`. Expanding `Y = Σ Y_{ji} |j⟩⟨i|` shows that this is the unique map
with `Tr(Φ*(X) Y) = Tr(X Φ(Y))` for all `X`, `Y`; for a Hermiticity-preserving `Φ` (e.g. a channel)
it also satisfies `Tr(Φ*(X)† Y) = Tr(X† Φ(Y))`. For `Φ(ρ) = Σ K ρ K†` it is `Φ*(X) = Σ K† X K`. -/
def hsDual {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (X * Φ (Matrix.single j i 1)).trace

end QCMILowerBound


