-- Prove2me | Definitions.hex_1e.hex_6a.Def_PauliPureTomo_dF
-- name    : PauliPureTomo_dF
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:45.973719+00:00
-- url     : https://prove2.me/theorems/1e6a5dcf-1ab1-5499-ad4d-f144f1562e1f
-- title:
--   Pure states, Frobenius distance $d_F$ and fidelity
-- statement:
--   An $n$-qubit vector is a function $\psi:\{0,1\}^n\to\mathbb C$ on computational basis strings (qubit $0$ first, bit $0$ is $|0\rangle$); it is a **pure state** when $\sum_z|\psi_z|^2=1$. With $\langle\varphi|\psi\rangle=\sum_z\overline{\varphi_z}\psi_z$ and $|\psi\rangle\langle\psi|$ the rank-one operator, Section 3.1 defines
--   $$d_F(|\psi\rangle,|\varphi\rangle):=\big\||\psi\rangle\langle\psi|-|\varphi\rangle\langle\varphi|\big\|_F ,$$
--   the Frobenius (Hilbert–Schmidt) norm $\|A\|_F=\big(\sum_{x,y}|A_{xy}|^2\big)^{1/2}$. The **fidelity** of two pure states is $|\langle\psi|\varphi\rangle|^2$. A **mixed state** (density matrix) is a positive semidefinite $2^n\times 2^n$ matrix of trace one.
--
--   **Formalization Note** Basis strings are the published `LindbladTolerant.Testing.Qubits n = Fin n → Bool` and $\|\cdot\|_F$ is the published `hsNorm`. The identity $d_F=\sqrt{2(1-|\langle\psi|\varphi\rangle|^2)}$ for unit vectors (p. 6) is a lemma, not the definition. For $n=0$ a vector is a single amplitude.
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Section 3.1, p. 6

import Mathlib
import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model

/-!
# Pure states, overlap, Frobenius distance and fidelity

Grewal, Gupta, He, Sen, Singhal, *Nearly Time-Optimal Pure State Tomography with Pauli
Measurements*, arXiv:2601.04444v2, Section 3.1 (p. 6).

An `n`-qubit vector is a function on computational basis strings `Qubits n = Fin n → Bool`
(the published `LindbladTolerant.Testing.Qubits`; `false` is `|0⟩`, qubit `0` is the first
qubit). `dF ψ φ` is the Frobenius norm of `|ψ⟩⟨ψ| − |φ⟩⟨φ|`, computed with the published
Hilbert–Schmidt norm `hsNorm`; the identity `dF = √(2(1 − |⟨ψ|φ⟩|²))` for unit vectors is a
lemma of the paper, not the definition.
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder
noncomputable section

namespace PauliPureTomo

open LindbladTolerant.Testing

/-- Amplitude vectors of `n` qubits, indexed by computational basis strings. -/
abbrev Vec (n : ℕ) := Qubits n → ℂ

/-- The inner product `⟨φ|ψ⟩ = Σ_z conj(φ z) ψ z`. -/
def inner {n : ℕ} (φ ψ : Vec n) : ℂ := ∑ z, star (φ z) * ψ z

/-- `ψ` is a pure state: a unit vector, `Σ_z |ψ z|² = 1`. -/
def IsUnitVec {n : ℕ} (ψ : Vec n) : Prop := ∑ z, Complex.normSq (ψ z) = 1

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def proj {n : ℕ} (ψ : Vec n) : Op (Qubits n) := fun x y => ψ x * star (ψ y)

/-- Section 3.1: `d_F(|ψ⟩,|φ⟩) := ‖|ψ⟩⟨ψ| − |φ⟩⟨φ|‖_F`. -/
def dF {n : ℕ} (ψ φ : Vec n) : ℝ := hsNorm (proj ψ - proj φ)

/-- The fidelity `|⟨ψ|φ⟩|²` of two pure states. -/
def fidelity {n : ℕ} (ψ φ : Vec n) : ℝ := Complex.normSq (inner ψ φ)

/-- A density matrix (mixed state): positive semidefinite with unit trace. -/
def IsDensity {n : ℕ} (ρ : Op (Qubits n)) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

end PauliPureTomo


