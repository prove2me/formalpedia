-- Prove2me | Definitions.hex_b2.hex_a6.Def_QEntropyRemainder_PetzMap
-- name    : QEntropyRemainder_PetzMap
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:49.705335+00:00
-- url     : https://prove2.me/theorems/b2a65b5b-48ef-5695-8a4b-36c436deac52
-- title:
--   The Petz map $T_\rho(\tau_1)=\rho_{12}^{1/2}(\rho_1^{-1/2}\tau_1\rho_1^{-1/2}\otimes I_2)\rho_{12}^{1/2}$
-- statement:
--   For a density matrix $\rho_{12}$ on $\mathcal H_1\otimes\mathcal H_2$ with $\rho_1=\operatorname{Tr}_2\rho_{12}$ and an operator $\tau_1$ on $\mathcal H_1$,
--   $$T_\rho(\tau_1)=\rho_{12}^{1/2}\,\big(\rho_1^{-1/2}\tau_1\rho_1^{-1/2}\otimes I_2\big)\,\rho_{12}^{1/2}$$
--   (p. 5; the paper omits $\otimes I_2$).
--
--   **Formalization Note** $\rho_1^{-1/2}$ is the matrix inverse of $\sqrt{\rho_1}$; it is meaningful when $\rho_1$ is positive definite, which the only statement using $T_\rho$ assumes.
-- source:
--   E. A. Carlen, E. H. Lieb, Remainder Terms for Some Quantum Entropy Inequalities, arXiv:1402.3840v2, Section 2.2, p. 5

import Mathlib
import Definitions.hex_5b.hex_e2.Def_QEntropyRemainder_MatrixFunctions
import Definitions.hex_2e.hex_0b.Def_QEntropyRemainder_PartialTrace

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QEntropyRemainder

/-!
# The Petz map `T_ρ`

Carlen and Lieb, arXiv:1402.3840v2, Section 2.2, p. 5: for a density matrix `ρ₁₂` on `H₁ ⊗ H₂`
and every operator `τ₁` on `H₁`,
`T_ρ(τ₁) = ρ₁₂^{1/2} ρ₁^{−1/2} τ₁ ρ₁^{−1/2} ρ₁₂^{1/2}`, where `ρ₁ = Tr₂ ρ₁₂` and the middle factor
acts on `H₁ ⊗ H₂` as `(ρ₁^{−1/2} τ₁ ρ₁^{−1/2}) ⊗ I₂` (the paper omits `⊗ I₂`).
`ρ₁^{−1/2}` is the matrix inverse of `√ρ₁`; it is meaningful when `ρ₁` is positive definite, which
every statement about `T_ρ` assumes.
-/

/-- The Petz map `T_ρ(τ₁) = ρ₁₂^{1/2} ((ρ₁^{−1/2} τ₁ ρ₁^{−1/2}) ⊗ I₂) ρ₁₂^{1/2}` (p. 5). -/
def petzMap {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (τ : Matrix ι ι ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  msqrt ρ * (((msqrt (ptrace2 ρ))⁻¹ * τ * (msqrt (ptrace2 ρ))⁻¹) ⊗ₖ (1 : Matrix κ κ ℂ)) * msqrt ρ

end QEntropyRemainder


