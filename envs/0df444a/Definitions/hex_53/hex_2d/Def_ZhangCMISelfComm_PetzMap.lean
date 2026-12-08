-- Prove2me | Definitions.hex_53.hex_2d.Def_ZhangCMISelfComm_PetzMap
-- name    : ZhangCMISelfComm_PetzMap
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:56.429008+00:00
-- url     : https://prove2.me/theorems/532d5626-5901-5a90-9159-fbca376e9d2b
-- title:
--   Hilbert–Schmidt adjoint $\Phi^\dagger$ and the Petz map $\Phi^\dagger_\sigma=\mathrm{Ad}_{\sigma^{1/2}}\circ\Phi^\dagger\circ\mathrm{Ad}_{\Phi(\sigma)^{-1/2}}$ (Eq. (1.7))
-- statement:
--   Let $\Phi$ be a linear map from operators on $\mathcal H$ to operators on $\mathcal H'$ (finite-dimensional).
--
--   - $\Phi^\dagger$ is its adjoint for the Hilbert–Schmidt inner product $\langle X,Y\rangle=\operatorname{Tr}X^\dagger Y$: $\operatorname{Tr}\big((\Phi X)^\dagger Y\big)=\operatorname{Tr}\big(X^\dagger\Phi^\dagger(Y)\big)$. Entrywise, $\Phi^\dagger(Y)_{ij}=\operatorname{Tr}\big((\Phi E_{ij})^\dagger Y\big)$ with $E_{ij}$ the matrix units. For $\Phi=\operatorname{Tr}_C$, $\Phi^\dagger(Y)=Y\otimes 1_C$.
--   - The **Petz map** at $\sigma$ (Eq. (1.7)): $\Phi^\dagger_\sigma(X)=\sigma^{1/2}\,\Phi^\dagger\big(\Phi(\sigma)^{-1/2}X\,\Phi(\sigma)^{-1/2}\big)\,\sigma^{1/2}$, with $\Phi(\sigma)^{-1/2}$ the generalized inverse square root.
-- source:
--   L. Zhang, Conditional mutual information and self-commutator, arXiv:1212.5023v2, Section 1 (p. 2) and Theorem 1.1, Eq. (1.7) (p. 3)

import Mathlib
import Definitions.hex_8a.hex_5b.Def_ZhangCMISelfComm_MatrixFunctions

open scoped Matrix

noncomputable section

namespace ZhangCMISelfComm

/-!
# Adjoint of a linear map on matrices and the Petz map `Φ†_σ` (Eq. (1.7))

L. Zhang, arXiv:1212.5023v2, Section 1, p. 2 (channels) and Theorem 1.1, p. 3:
`Φ†_σ = Ad_{σ^{1/2}} ∘ Φ† ∘ Ad_{Φ(σ)^{-1/2}}`, where `Φ†` is the adjoint of `Φ` for the
Hilbert-Schmidt inner product `⟨X, Y⟩ = Tr(X† Y)` and `Ad_K(X) = K X K†`.
-/

variable {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

/-- The Hilbert-Schmidt adjoint `Φ†` of a linear map `Φ` on matrices: the unique map with
`Tr((Φ X)† Y) = Tr(X† Φ†(Y))`. Entrywise, `Φ†(Y)_{ij} = Tr((Φ E_{ij})† Y)` with `E_{ij}` the
matrix unit. (For `Φ = Tr_C` it is `Y ↦ Y ⊗ 1_C`.) -/
def hsAdjoint (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m' m' ℂ) (Y : Matrix m' m' ℂ) : Matrix m m ℂ :=
  Matrix.of fun i j => ((Φ (Matrix.single i j 1))ᴴ * Y).trace

/-- The Petz map `Φ†_σ(X) = σ^{1/2} Φ†(Φ(σ)^{-1/2} X Φ(σ)^{-1/2}) σ^{1/2}` (Eq. (1.7)), with
`Φ(σ)^{-1/2}` the generalized inverse square root (`0` on the kernel of `Φ(σ)`). -/
def petzMap (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m' m' ℂ) (σ : Matrix m m ℂ) (X : Matrix m' m' ℂ) :
    Matrix m m ℂ :=
  msqrt σ * hsAdjoint Φ (minvsqrt (Φ σ) * X * minvsqrt (Φ σ)) * msqrt σ

end ZhangCMISelfComm


