-- Prove2me | Definitions.hex_14.hex_ca.Def_KeylQIT_TwoQubit_Concurrence
-- name    : KeylQIT_TwoQubit_Concurrence
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:20:29.141486+00:00
-- url     : https://prove2.me/theorems/14caa98e-fee8-50fe-b592-1329b3c96c24
-- title:
--   Eqs. (3.3), (5.25)–(5.27): Bell basis, Bell diagonal states, $\Xi\rho\Xi$, $R=\sqrt{\sqrt\rho\,\Xi\rho\Xi\sqrt\rho}$ and Wootters' concurrence $C(\rho)$
-- statement:
--   Let $H=\mathbb C^2$ with canonical basis $|0\rangle,|1\rangle$ and $|jk\rangle=|j\rangle\otimes|k\rangle$. The **Bell basis** is $\Phi_0=(|11\rangle+|00\rangle)/\sqrt2$, $\Phi_j=i(1\otimes\sigma_j)\Phi_0$ for $j=1,2,3$ with the Pauli matrices $\sigma_j$ (Eq. (3.3)). A **Bell diagonal state** is a density matrix $\rho=\sum_{j=0}^3\lambda_j|\Phi_j\rangle\langle\Phi_j|$. With $\Xi=\xi\otimes\xi$, $\xi\varphi=\sigma_2\bar\varphi$, one has $\Xi\rho\Xi=(\sigma_2\otimes\sigma_2)\bar\rho(\sigma_2\otimes\sigma_2)$; $R=\sqrt{\sqrt\rho\,\Xi\rho\Xi\sqrt\rho}$ (Eq. (5.26)), and the **concurrence** is $C(\rho)=\max(0,2\lambda_1-\mathrm{tr}R)=\max(0,\lambda_1-\lambda_2-\lambda_3-\lambda_4)$ with $\lambda_1\ge\dots\ge\lambda_4$ the eigenvalues of $R$ (Eq. (5.27)).
--
--   **Formalization Note.** The page prints the prefactor of $\Phi_0$ as $1/2$; the same page says the Bell states are an orthonormal basis, so $1/\sqrt2$ is used. $\lambda_1$ is the supremum of the real spectrum of $R$; the first form $\max(0,2\lambda_1-\mathrm{tr}R)$ of (5.27) is formalized, which needs no ordering of the eigenvalues.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Eq. (3.3) and Bell diagonal states, p. 24; Eqs. (5.17), (5.25)–(5.27), pp. 67–69

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

open scoped Matrix Kronecker ComplexOrder

namespace KeylQIT.TwoQubit

/-!
# Two qubits: Bell basis, Bell diagonal states, Wootters' concurrence

M. Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, Eq. (3.3) and the
definition of Bell diagonal states, p. 24; Eqs. (5.17), (5.25)–(5.27), pp. 67–69.

`H = ℂ²` with canonical basis `|0⟩, |1⟩` is indexed by `Fin 2`; `H ⊗ H` by `Fin 2 × Fin 2`, the
product vector `|jk⟩ = |j⟩ ⊗ |k⟩` being the basis vector at `(j, k)`.
-/

/-- The two-qubit index type: `H ⊗ H` with `H = ℂ²`. -/
abbrev Q2 := Fin 2 × Fin 2

/-- The Pauli matrices `σ₁, σ₂, σ₃` (indexed `1, 2, 3`; index `0` gives the identity). -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- `Φ₀ = (|11⟩ + |00⟩)/√2`, Eq. (3.3), p. 24 (the page prints the prefactor `1/2`; the same page
states that the Bell states form an orthonormal basis, which needs `1/√2`). -/
noncomputable def bell0 : EuclideanSpace ℂ Q2 :=
  WithLp.toLp 2 (fun p => if p.1 = p.2 then ((Real.sqrt 2 : ℂ))⁻¹ else 0)

/-- **Bell basis**, Eq. (3.3), p. 24: `Φ₀` and `Φ_j = i (1 ⊗ σ_j) Φ₀`, `j = 1, 2, 3`. -/
noncomputable def bell (j : Fin 4) : EuclideanSpace ℂ Q2 :=
  if j = 0 then bell0
  else WithLp.toLp 2 (Complex.I • (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauli j) *ᵥ
    WithLp.ofLp bell0))

/-- **Bell diagonal state**, p. 24 (and p. 68): a density matrix of the form
`ρ = Σ_{j=0}^{3} λ_j |Φ_j⟩⟨Φ_j|`, i.e. a two-qubit state with eigenvectors `Φ_j`; the eigenvalues
`λ_j` are then automatically in `[0, 1]` with `Σ_j λ_j = 1`. -/
def IsBellDiagonal (ρ : Matrix Q2 Q2 ℂ) : Prop :=
  QAlgorithms.IsDensityMatrix ρ ∧
    ∃ w : Fin 4 → ℝ, ρ = ∑ j, (w j : ℂ) • QAlgorithms.pureDensity (bell j)

/-- `ρ ↦ ΞρΞ`, p. 67 and Eq. (5.25): `Ξ = ξ ⊗ ξ` with `ξ φ = σ₂ φ̄` (complex conjugation `φ̄` in
the canonical basis) is antiunitary, and `ΞρΞ = (σ₂ ⊗ σ₂) ρ̄ (σ₂ ⊗ σ₂)`, where `ρ̄` is the
entrywise complex conjugate of `ρ` (using `conj(σ₂ ⊗ σ₂) = σ₂ ⊗ σ₂`). -/
def spinFlip (ρ : Matrix Q2 Q2 ℂ) : Matrix Q2 Q2 ℂ :=
  (pauli 2 ⊗ₖ pauli 2) * ρ.map star * (pauli 2 ⊗ₖ pauli 2)

/-- `R = √(√ρ ΞρΞ √ρ)`, Eq. (5.26), p. 69 (square roots by the functional calculus of the
positive semidefinite matrices `ρ` and `√ρ ΞρΞ √ρ`). -/
noncomputable def woottersR (ρ : Matrix Q2 Q2 ℂ) : Matrix Q2 Q2 ℂ :=
  cfc Real.sqrt (cfc Real.sqrt ρ * spinFlip ρ * cfc Real.sqrt ρ)

/-- **Concurrence** of a two-qubit state, Eq. (5.27), p. 69:
`C(ρ) = max(0, 2λ₁ − tr R) = max(0, λ₁ − λ₂ − λ₃ − λ₄)`, with `λ₁` the biggest eigenvalue of the
hermitian matrix `R` of (5.26) and `λ₁, …, λ₄` its eigenvalues (with multiplicity). -/
noncomputable def concurrence (ρ : Matrix Q2 Q2 ℂ) : ℝ :=
  max 0 (2 * sSup (spectrum ℝ (woottersR ρ)) - (woottersR ρ).trace.re)

/-- Sanity check: `Φ₁ = i(1 ⊗ σ₁)Φ₀`. -/
example : bell 1 = WithLp.toLp 2 (Complex.I • (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauli 1) *ᵥ
    WithLp.ofLp bell0)) := rfl

end KeylQIT.TwoQubit


