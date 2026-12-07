-- Prove2me | Definitions.hex_81.hex_33.Def_QCatCVQC_Prelim_Quantum
-- name    : QCatCVQC_Prelim_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:11.173994+00:00
-- url     : https://prove2.me/theorems/813305b2-ac75-50d2-afc0-ba06923b1a2e
-- title:
--   Quantum states, effects, trace and half-diamond distance, ES_{\ge a} (Definitions 1, 2)
-- statement:
--   Finite-dimensional quantum preliminaries of Section 3.1. A register with computational basis $\iota$ carries vectors $\iota\to\mathbb C$; a **density operator** is positive semidefinite with unit trace; an **effect** $0\le E\le I$ is the accepting operator of a binary-outcome measurement (not necessarily projective), accepting $\rho$ with probability $\mathrm{Tr}(E\rho)$ and $|\psi\rangle$ with probability $\langle\psi|E|\psi\rangle$.
--
--   **Definition 1.** $ES_{\ge a}(V)$ is the span of the eigenvectors of $V$ with eigenvalue at least $a$; $ES_{\le b}(V)$ is defined similarly.
--
--   The **trace distance** of $\rho,\sigma$ is $\tfrac12\|\rho-\sigma\|_1$ with $\|M\|_1=\mathrm{Tr}\sqrt{M^\dagger M}$.
--
--   **Definition 2.** The half diamond distance between channels $\Phi_1,\Phi_2$ is
--
--   $$\tfrac12\|\Phi_1-\Phi_2\|_\diamond=\max_\rho\tfrac12\big\|(\Phi_1\otimes I)\rho-(\Phi_2\otimes I)\rho\big\|_1,$$
--
--   the maximum over states $\rho$ of the input register together with a reference of the same dimension.
--
--   The module also fixes channels (finite Kraus families), partial traces, computational-basis dephasing $\mathcal D_Z$, entrywise complex conjugation (the bar of Theorem 11), and the splitting $\{0,1\}^{a+b}\cong\{0,1\}^a\times\{0,1\}^b$.
--
--   **Formalization Note** The maximum in Definition 2 is a real `sSup`; for channels the set is nonempty and bounded by $1$.
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 14 (PDF 17), Section 3.1, Definitions 1 and 2

import Mathlib

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QCatCVQC

/-! # Finite-dimensional quantum preliminaries (Section 3.1)

Kalai, Khurana, Raizes, *How to Classically Verify a Quantum Cat without Killing it*,
arXiv:2602.09282v2, Section 3.1, p. 14 (PDF 17), Definitions 1 and 2.

States, effects and channels live on `ι → ℂ` for a finite index type `ι` (a register's
computational basis). Rows of a matrix are outputs, columns inputs. -/

/-- A register of `n` qubits: its computational basis is `{0,1}^n`. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- The computational basis vector `|y⟩`. -/
def ket {ι : Type*} [DecidableEq ι] (y : ι) : ι → ℂ := fun z => if z = y then 1 else 0

/-- The (unnormalized) rank-one operator `|v⟩⟨v|`. -/
def proj {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec v (star v)

/-- `v` is a unit vector: `⟨v|v⟩ = 1`. -/
def IsUnitVec {ι : Type*} [Fintype ι] (v : ι → ℂ) : Prop := star v ⬝ᵥ v = 1

/-- A density operator (mixed state): positive semidefinite with unit trace. -/
def IsDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- A subnormalized state: positive semidefinite with trace at most one. -/
def IsSubDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace.re ≤ 1

/-- An effect `0 ≤ E ≤ I`: the accepting operator of a binary-outcome measurement
(not necessarily projective), Section 3.1, p. 14. -/
def IsEffect {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- An orthogonal projector. -/
def IsProjector {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) : Prop := Pᴴ = P ∧ P * P = P

/-- `Tr(E ρ)`: the probability that the binary-outcome measurement with accepting effect `E`
accepts the state `ρ` (p. 14: `Tr[V|ψ⟩] = ⟨ψ|V|ψ⟩`). -/
def accProb {ι : Type*} [Fintype ι] (E ρ : Matrix ι ι ℂ) : ℝ := (E * ρ).trace.re

/-- `⟨v|E|v⟩` (real part). -/
def expect {ι : Type*} [Fintype ι] (E : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ (E *ᵥ v)).re

/-- **Definition 1** (p. 14): `ES_{≥a}(V)`, the span of the eigenvectors of `V` with eigenvalue at
least `a`. -/
def ESge {ι : Type*} [Fintype ι] (V : Matrix ι ι ℂ) (a : ℝ) : Submodule ℂ (ι → ℂ) :=
  Submodule.span ℂ {v | ∃ e : ℝ, a ≤ e ∧ V *ᵥ v = (e : ℂ) • v}

/-- **Definition 1** (p. 14): `ES_{≤b}(V)`, the span of the eigenvectors of `V` with eigenvalue at
most `b`. -/
def ESle {ι : Type*} [Fintype ι] (V : Matrix ι ι ℂ) (b : ℝ) : Submodule ℂ (ι → ℂ) :=
  Submodule.span ℂ {v | ∃ e : ℝ, e ≤ b ∧ V *ᵥ v = (e : ℂ) • v}

/-- Entrywise complex conjugation in the computational basis (the bar of Theorem 11, and
`E^*` of Lemma 10). -/
def conjEntry {ι κ : Type*} (M : Matrix ι κ ℂ) : Matrix ι κ ℂ := M.map (starRingEnd ℂ)

/-- The trace norm `‖M‖₁ = Tr √(M†M)`. -/
def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ :=
  (cfc Real.sqrt (Mᴴ * M)).trace.re

/-- The trace distance `½‖ρ − σ‖₁` (p. 14). -/
def traceDist {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  traceNorm (ρ - σ) / 2

/-- Partial trace over the second factor. -/
def ptrace2 {α β : Type*} [Fintype β] (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  Matrix.of fun a a' => ∑ b, ρ (a, b) (a', b)

/-- Partial trace over the first factor. -/
def ptrace1 {α β : Type*} [Fintype α] (ρ : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun b b' => ∑ a, ρ (a, b) (a, b')

/-- A superoperator: a map from operators on `ι` to operators on `κ`. -/
abbrev Superop (ι κ : Type*) := Matrix ι ι ℂ → Matrix κ κ ℂ

/-- `ρ ↦ Σ_j K_j ρ K_j†`. -/
def krausMap {K ι κ : Type*} [Fintype K] [Fintype ι] (E : K → Matrix κ ι ℂ) : Superop ι κ :=
  fun ρ => ∑ j, E j * ρ * (E j)ᴴ

/-- A quantum channel: a map with a finite Kraus family `Σ_j K_j† K_j = I` (completely positive and
trace preserving). -/
def IsChannel {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (Φ : Superop ι κ) : Prop :=
  ∃ (m : ℕ) (E : Fin m → Matrix κ ι ℂ), ∑ j, (E j)ᴴ * E j = 1 ∧ ∀ ρ, Φ ρ = krausMap E ρ

/-- `Φ ⊗ I_R`: the superoperator `Φ` on the first factor, the identity on a reference `R`. -/
def tensorId {ι κ : Type*} (R : Type*) (Φ : Superop ι κ) : Superop (ι × R) (κ × R) :=
  fun X => Matrix.of fun p q => Φ (Matrix.of fun i i' => X (i, p.2) (i', q.2)) p.1 q.1

/-- **Definition 2** (p. 14): the half diamond distance
`½‖Φ₁ − Φ₂‖_⋄ = max_ρ ½‖(Φ₁ ⊗ I)ρ − (Φ₂ ⊗ I)ρ‖₁`, the maximum over density operators `ρ` on the
input register together with a reference register of the same dimension.

**Formalization Note** The maximum is written as `sSup`; for channels the set is nonempty and
bounded by `1`. -/
def halfDiamond {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ₁ Φ₂ : Superop ι κ) : ℝ :=
  sSup {d : ℝ | ∃ ρ : Matrix (ι × ι) (ι × ι) ℂ, IsDensity ρ ∧
    d = traceDist (tensorId ι Φ₁ ρ) (tensorId ι Φ₂ ρ)}

/-- The identity superoperator. -/
def idOp {ι : Type*} : Superop ι ι := fun ρ => ρ

/-- Computational-basis dephasing `D_Z`: keep the diagonal, erase the off-diagonal entries. -/
def dephaseZ {ι : Type*} [DecidableEq ι] : Superop ι ι := fun ρ => Matrix.diagonal fun i => ρ i i

/-- Conjugation by a fixed matrix, `ρ ↦ A ρ A†`. -/
def conjBy {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ) : Superop ι κ := fun ρ => A * ρ * Aᴴ

/-- The `n`-qubit all-zero string. -/
def zeros (n : ℕ) : Bits n := fun _ => false

/-- The equivalence `{0,1}^{a+b} ≃ {0,1}^a × {0,1}^b` (first `a` wires, then the last `b`). -/
def splitBits (a b : ℕ) : Bits (a + b) ≃ Bits a × Bits b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool)

/-- An operator on `a` qubits tensored with one on `b` qubits, as an operator on `a + b` qubits. -/
def kronBits {a b : ℕ} (A : Matrix (Bits a) (Bits a) ℂ) (B : Matrix (Bits b) (Bits b) ℂ) :
    Matrix (Bits (a + b)) (Bits (a + b)) ℂ :=
  Matrix.reindex (splitBits a b).symm (splitBits a b).symm (A ⊗ₖ B)

end QCatCVQC


