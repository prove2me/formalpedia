-- Prove2me | Definitions.hex_40.hex_13.Def_EisertEntQIT_Negativity_Concurrence
-- name    : EisertEntQIT_Negativity_Concurrence
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:05:41.23258+00:00
-- url     : https://prove2.me/theorems/40132421-8a18-5e03-b015-a57c081a1ac8
-- title:
--   Two-qubit concurrence $E_C$, Werner states $\rho_W$ and pure states
-- statement:
--   Two qubits: $\mathcal H=\mathbb C^2\otimes\mathbb C^2$, indexed by pairs $(a,b)\in\{0,1\}^2$.
--
--   - **Concurrence** (Eq. (2.25), p. 26). With $\sigma_y=\begin{pmatrix}0&-i\\ i&0\end{pmatrix}$, $\tilde\sigma=(\sigma_y\otimes\sigma_y)\sigma^*(\sigma_y\otimes\sigma_y)$ ($\sigma^*$ the entrywise complex conjugate), and $\mu_1\ge\mu_2\ge\mu_3\ge\mu_4$ the ordered eigenvalues of $(\sqrt\sigma\,\tilde\sigma\sqrt\sigma)^{1/2}$, $E_C(\sigma)=\max\{0,\mu_1-\mu_2-\mu_3-\mu_4\}$.
--   - **Werner states** (Eq. (2.24), p. 26). $\rho_W=\lambda|\psi^-\rangle\langle\psi^-|+(1-\lambda)\mathbb 1/4$ with $\lambda\in[0,1]$ and $|\psi^-\rangle=(|01\rangle-|10\rangle)/\sqrt2$.
--   - **Pure states.** $\sigma=|\psi\rangle\langle\psi|$ with $\|\psi\|=1$.
--
--   **Formalization Note** Square roots are taken with the continuous functional calculus for Hermitian matrices. The ordered eigenvalues are Mathlib's antitone list `eigenvalues₀`, indexed from $0$ (so $\mu_1,\dots,\mu_4$ are the entries $0,\dots,3$). The lemma `concurrenceMatrix_isHermitian` (with proof) records that $(\sqrt\sigma\,\tilde\sigma\sqrt\sigma)^{1/2}$ is Hermitian, so that the list is defined.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Eqs. (2.24)-(2.25), p. 26

import Mathlib
import Definitions.hex_a8.hex_45.Def_EisertEntQIT_Negativity_Basic

set_option autoImplicit false

/-!
# Two-qubit concurrence, pure states and Werner states

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, p. 26:
* Werner states `ρ_W = λ |ψ⁻⟩⟨ψ⁻| + (1 − λ) 1/4`, `λ ∈ [0, 1]` (Eq. (2.24)), with the singlet
  `|ψ⁻⟩ = (|01⟩ − |10⟩)/√2`;
* the concurrence: with `σ̃ = (σ_y ⊗ σ_y) σ* (σ_y ⊗ σ_y)` (`σ*` the entrywise complex conjugate,
  `σ_y` the Pauli matrix) and `μ₁ ≥ μ₂ ≥ μ₃ ≥ μ₄` the ordered eigenvalues of
  `(√σ σ̃ √σ)^{1/2}`, `E_C(σ) = max{0, μ₁ − μ₂ − μ₃ − μ₄}` (Eq. (2.25)).

Two qubits are indexed by `Fin 2 × Fin 2` (Alice's qubit first); square roots of Hermitian
matrices are taken with Mathlib's continuous functional calculus (`cfc Real.sqrt`), and the
ordered eigenvalues are Mathlib's `Matrix.IsHermitian.eigenvalues₀` (antitone).
-/

namespace EisertEntQIT.Negativity

open Matrix
open scoped Kronecker

/-- The Pauli matrix `σ_y = [[0, −i], [i, 0]]`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- The spin-flipped matrix `σ̃ = (σ_y ⊗ σ_y) σ* (σ_y ⊗ σ_y)` (p. 26). -/
def spinFlip (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (pauliY ⊗ₖ pauliY) * σ.map (starRingEnd ℂ) * (pauliY ⊗ₖ pauliY)

/-- The matrix `(√σ σ̃ √σ)^{1/2}` whose eigenvalues define the concurrence (p. 26). -/
noncomputable def concurrenceMatrix (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  cfc Real.sqrt (cfc Real.sqrt σ * spinFlip σ * cfc Real.sqrt σ)

/-- `(√σ σ̃ √σ)^{1/2}` is Hermitian (it is an output of the real functional calculus). -/
theorem concurrenceMatrix_isHermitian (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (concurrenceMatrix σ).IsHermitian :=
  (cfc_predicate (p := IsSelfAdjoint) Real.sqrt _ : IsSelfAdjoint _)

/-- The ordered eigenvalues `μ₁ ≥ μ₂ ≥ μ₃ ≥ μ₄` of `(√σ σ̃ √σ)^{1/2}` (p. 26), indexed from `0`. -/
noncomputable def concurrenceEigenvalues (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Fin (Fintype.card (Fin 2 × Fin 2)) → ℝ :=
  (concurrenceMatrix_isHermitian σ).eigenvalues₀

/-- The concurrence `E_C(σ) = max{0, μ₁ − μ₂ − μ₃ − μ₄}` (Eq. (2.25), p. 26). -/
noncomputable def concurrence (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  max 0 (concurrenceEigenvalues σ ⟨0, by decide⟩ - concurrenceEigenvalues σ ⟨1, by decide⟩
    - concurrenceEigenvalues σ ⟨2, by decide⟩ - concurrenceEigenvalues σ ⟨3, by decide⟩)

/-- The singlet vector `|ψ⁻⟩ = (|01⟩ − |10⟩)/√2` (p. 26). -/
noncomputable def singlet : Fin 2 × Fin 2 → ℂ := fun x =>
  if x = (0, 1) then (1 / Real.sqrt 2 : ℝ) else if x = (1, 0) then (-1 / Real.sqrt 2 : ℝ) else 0

/-- The Werner state `ρ_W = λ |ψ⁻⟩⟨ψ⁻| + (1 − λ) 1/4` (Eq. (2.24), p. 26). -/
noncomputable def wernerState (lam : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (lam : ℂ) • vecMulVec singlet (star singlet) + (((1 - lam) / 4 : ℝ) : ℂ) • 1

/-- `σ` is a Werner state: `σ = ρ_W` for some `λ ∈ [0, 1]` (Eq. (2.24), p. 26). -/
def IsWernerState (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ σ = wernerState lam

/-- `σ` is a pure state `|ψ⟩⟨ψ|` with `‖ψ‖ = 1`. -/
def IsPureState {d : Type} [Fintype d] (σ : Matrix d d ℂ) : Prop :=
  ∃ ψ : d → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 ∧ σ = vecMulVec ψ (star ψ)

end EisertEntQIT.Negativity


