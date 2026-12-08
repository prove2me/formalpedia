-- Prove2me | Definitions.hex_3e.hex_57.Def_MadhokDiscord_StateClasses
-- name    : MadhokDiscord_StateClasses
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:50.78761+00:00
-- url     : https://prove2.me/theorems/3e57aa48-e7fa-5335-bcd7-9c78f06c99ed
-- title:
--   Separable states and two-qubit Bell-diagonal states
-- statement:
--   * **Separable state** of $A\otimes B$: $\rho=\sum_kq_k\,\sigma_k\otimes\tau_k$, a finite convex combination ($q_k\ge0$, $\sum_kq_k=1$) of products of density matrices.
--   * **Bell basis** of two qubits: $\beta_0=(|00\rangle+|11\rangle)/\sqrt2$, $\beta_1=(|00\rangle-|11\rangle)/\sqrt2$, $\beta_2=(|01\rangle+|10\rangle)/\sqrt2$, $\beta_3=(|01\rangle-|10\rangle)/\sqrt2$.
--   * **Two-qubit Bell-diagonal state**: $\rho=\sum_{k=0}^3\lambda_k|\beta_k\rangle\langle\beta_k|$ with $\lambda$ a probability vector.
--
--   **Formalization Note** Finite decompositions suffice for separability in finite dimension (Carathéodory).
-- source:
--   Madhok, Datta, arXiv:1008.4135v2, Single-copy cases, p. 4

import Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic

open scoped ComplexConjugate

namespace MadhokDiscord

/-!
# Separable and two-qubit Bell-diagonal states

Madhok, Datta, arXiv:1008.4135v2, p. 4: "Since the DCR is additive for separable states [12] …
A more interesting set of states for which discord is additive are the Bell-diagonal states …
Quantum discord of Bell diagonal states of two qubits …".
-/

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Separable state** of `A ⊗ B`: a finite convex combination `ρ = Σ_k q_k σ_k ⊗ τ_k` of
products of density matrices (finitely many terms suffice in finite dimension, by
Carathéodory). Such a `ρ` is itself a density matrix. -/
def IsSeparable (ρ : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ (m : ℕ) (q : Fin m → ℝ) (σ : Fin m → Matrix A A ℂ) (τ : Fin m → Matrix B B ℂ),
    (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 ∧
    (∀ k, QAlgorithms.IsDensityMatrix (σ k)) ∧ (∀ k, QAlgorithms.IsDensityMatrix (τ k)) ∧
    ρ = ∑ k, (q k : ℂ) • Matrix.kronecker (σ k) (τ k)

/-- Coefficients of the Bell basis in the computational basis `|00⟩, |01⟩, |10⟩, |11⟩`
(rows: `Φ⁺, Φ⁻, Ψ⁺, Ψ⁻`, before the factor `1/√2`). -/
def bellCoeff : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 1;
     1, 0, 0, -1;
     0, 1, 1, 0;
     0, 1, -1, 0]

/-- The **Bell basis** of two qubits: `β₀ = (|00⟩ + |11⟩)/√2`, `β₁ = (|00⟩ − |11⟩)/√2`,
`β₂ = (|01⟩ + |10⟩)/√2`, `β₃ = (|01⟩ − |10⟩)/√2`, as vectors on `Fin 2 × Fin 2`
(`(i, j) ↦ |ij⟩`, index `2i + j` of `bellCoeff`). -/
noncomputable def bellVec (k : Fin 4) (x : Fin 2 × Fin 2) : ℂ :=
  bellCoeff k (finProdFinEquiv x) / (Real.sqrt 2 : ℂ)

/-- **Two-qubit Bell-diagonal state**: `ρ = Σ_{k} λ_k |β_k⟩⟨β_k|` for a probability vector `λ` on
the four Bell states. -/
def IsBellDiagonal (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∃ lam : Fin 4 → ℝ, (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k = 1 ∧
    ρ = ∑ k, (lam k : ℂ) • Matrix.vecMulVec (bellVec k) (star (bellVec k))

/-! ### Sanity tests -/

example : bellVec 1 (1, 1) = -1 / (Real.sqrt 2 : ℂ) := by
  simp [bellVec, bellCoeff, finProdFinEquiv]

example : bellVec 3 (1, 0) = -1 / (Real.sqrt 2 : ℂ) := by
  simp [bellVec, bellCoeff, finProdFinEquiv]

example : bellVec 2 (0, 1) = 1 / (Real.sqrt 2 : ℂ) := by
  simp [bellVec, bellCoeff, finProdFinEquiv]

example : bellVec 0 (0, 1) = 0 := by
  simp [bellVec, bellCoeff, finProdFinEquiv]

end MadhokDiscord


