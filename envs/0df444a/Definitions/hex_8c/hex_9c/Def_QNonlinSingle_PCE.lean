-- Prove2me | Definitions.hex_8c.hex_9c.Def_QNonlinSingle_PCE
-- name    : QNonlinSingle_PCE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:45.303127+00:00
-- url     : https://prove2.me/theorems/8c9c3ef4-334f-5e1e-802d-65918f50b824
-- title:
--   The principal-component setting (Definition 1, (S88))
-- statement:
--   `IsGappedState ρ λ ψ µ`: $\rho$ is a density operator, $\langle\psi|\psi\rangle=1$, $\rho\psi=\lambda\psi$, and every vector $\varphi\perp\psi$ satisfies $\langle\varphi|\rho|\varphi\rangle\le(\lambda-\mu)\langle\varphi|\varphi\rangle$. Equivalently, in the spectral decomposition (S88) $\rho=\lambda|\psi\rangle\langle\psi|+\sum_{i\ge2}\lambda_i|\psi_i\rangle\langle\psi_i|$ every other eigenvalue satisfies $\lambda_i\le\lambda_2\le\lambda-\mu$; so for $\mu>0$, $\lambda$ is the largest eigenvalue and $\psi$ its eigenvector (unique up to phase). For $d=1$ there is no other eigenvalue. `expVal O ψ` $=\langle\psi|O|\psi\rangle$.
-- source:
--   arXiv:2605.09958v2, SM Definition 1 and Eq. (S88), p. 16 (PDF 26)

import Mathlib
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic

open Matrix

noncomputable section

namespace QNonlinSingle

/-! The principal-component setting (arXiv:2605.09958v2, Definition 1 and Eq. (S88),
SM p. 16 = PDF 26). -/

/-- `ρ` is a state with largest eigenvalue `lam`, normalized eigenvector `ψ` and spectral gap
`lam − λ₂ ≥ µ` (S88): `ρψ = lam ψ`, `⟨ψ|ψ⟩ = 1`, and every vector `φ ⊥ ψ` has
`⟨φ|ρ|φ⟩ ≤ (lam − µ)⟨φ|φ⟩`, i.e. all other eigenvalues `λ₂ ≥ ⋯ ≥ λ_d` are at most `lam − µ`
(for `d = 1` there is no other eigenvalue). -/
def IsGappedState {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (lam : ℝ) (ψ : Fin d → ℂ)
    (mu : ℝ) : Prop :=
  IsDensity ρ ∧ star ψ ⬝ᵥ ψ = 1 ∧ ρ *ᵥ ψ = (lam : ℂ) • ψ ∧
    ∀ φ : Fin d → ℂ, star ψ ⬝ᵥ φ = 0 →
      (star φ ⬝ᵥ (ρ *ᵥ φ)).re ≤ (lam - mu) * (star φ ⬝ᵥ φ).re

/-- `⟨ψ|O|ψ⟩` (real part; real for Hermitian `O`). -/
def expVal {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (O *ᵥ ψ)).re

end QNonlinSingle


