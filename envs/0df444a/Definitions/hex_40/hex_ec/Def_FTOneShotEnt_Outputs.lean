-- Prove2me | Definitions.hex_40.hex_ec.Def_FTOneShotEnt_Outputs
-- name    : FTOneShotEnt_Outputs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:22:30.265047+00:00
-- url     : https://prove2.me/theorems/40ecac97-8eb7-5a6f-a0c5-22f116829e7d
-- title:
--   Post-measurement states, Bell success probability, Gibbs states and output distributions
-- statement:
--   Observable quantities of the main results.
--
--   1. **Pure states.** For a circuit $U$ of unitaries and a Pauli fault $E$ on its wires, $|\tilde\Psi_E\rangle=\tilde U|0^V\rangle$; for $E$ trivial this is $|\Psi\rangle=U|0^V\rangle$ (Eq. (1.1)).
--   2. **Measurement and correction (Theorem 1).** For two qubits $Q_1\neq Q_2$ and an outcome $z\in\{0,1\}^{V\setminus\{Q_1,Q_2\}}$, the post-measurement state is $|\Psi(z)\rangle=(I_{Q_1Q_2}\otimes\langle z|)|\Psi\rangle$, unnormalized. Given a correction $P:\{0,1\}^{V\setminus\{Q_1,Q_2\}}\to\mathsf P_1$, the Bell success probability of a normalized $|\psi\rangle$ is
--   $$\sum_z \big\| |\psi(z)\rangle\big\|^2\,\mathbf 1\Big[(P(z)_{Q_1}\otimes I_{Q_2})|\psi(z)\rangle\propto|\Phi\rangle\Big],$$
--   the probability over the Born-rule outcome $z$ that the corrected state is the Bell state.
--   3. **Mixed states (Corollary 8.3.1).** For a state $\rho$, the measured and corrected state of $Q_1Q_2$ is $\sum_z(P(z)_{Q_1}\otimes I)(I\otimes\langle z|)\rho(I\otimes|z\rangle)(P(z)_{Q_1}\otimes I)^\dagger$. A family of commuting Pauli terms consists of Hermitian Pauli operators $S_v$ (a Pauli string times a phase, $S_v^2=I$) that commute pairwise; $H=-\sum_vS_v$ is a commuting stabilizer Hamiltonian, and $\rho_\beta=e^{-\beta H}/\operatorname{tr}e^{-\beta H}$ its Gibbs state.
--   4. **Output distributions (Section 3, Theorem 5.4.1).** The output distribution of a circuit run on $|0^V\rangle$ and read in the computational basis is $p(z)=\langle z|C(|0^V\rangle\langle0^V|)|z\rangle$, which for a prepare-and-measure circuit is $|\langle z|U_s\cdots U_1|0^N\rangle|^2$ (Eq. (3.1)). For a noisy circuit whose measurement record $x$ is post-processed (error-free) into $\mathrm{dec}(x)$, the output distribution is the probability of $\mathrm{dec}(x)=z$. The variational distance is $\frac12\sum_z|p(z)-q(z)|$.
--   5. **Gate sets.** Theorem 4.5.2 uses circuits of the form of Section 4.1 over $\{|0\rangle,H,S,T,\mathrm{CNOT},\mathrm{id},Z\text{-measurement}\}$: non-adaptive, preparations in the first layer, measurements in the last. A prepare-and-measure Clifford circuit prepares every qubit in $|0\rangle$, applies one- and two-qubit Clifford unitaries and measures every qubit.
--
--   These quantities express the success of one-shot entanglement generation and of fault-tolerant sampling.
--
--   **Formalization Note** The Pauli correction acts on $Q_1$, the first factor of the two-qubit register. Proportionality allows the zero vector, which occurs only for outcomes of probability $0$.
-- source:
--   arXiv:2604.05870v1, Theorem 1 and Eqs. (1.1)-(1.3) (pp. 5-6), Section 3 and Eq. (3.1) (p. 21), Section 4.1 (p. 29), Theorem 4.5.2 and its proof (pp. 37, 28), Theorem 5.4.1 (p. 56), Corollaries 8.2.2 and 8.3.1 (pp. 70-72)

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits

/-!
# Output states, localizable entanglement and output distributions

Harley and König, arXiv:2604.05870v1: the state `|Ψ⟩ = U|0^V⟩`, the post-measurement states
`|Ψ(z)⟩ ∝ (I_{Q₁Q₂} ⊗ ⟨z|)|Ψ⟩` and the Pauli correction `P(z)` of Theorem 1 (Eqs. (1.1)–(1.3)) and
Corollary 8.2.2; the Gibbs state `ρ_β = e^{-βH}/tr e^{-βH}` of a commuting Pauli (stabilizer)
Hamiltonian and its measured and corrected output (Corollary 8.3.1); the output distribution of a
prepare-and-measure circuit (Eq. (3.1)) and the decoded output distribution of a noisy circuit
(Theorem 5.4.1); the gate sets of Theorems 4.5.2 and 5.4.1 (Sections 3, 4.1, 5.1).
-/

namespace FTOneShotEnt

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Pure states of unitary circuits -/

/-- The all-zero basis vector `|0^V⟩`. -/
def zeroVec : (V → Fin 2) → ℂ := fun i => if ∀ v, i v = 0 then 1 else 0

/-- The all-zero state `|0^V⟩⟨0^V|`. -/
def zeroState : Op V := Matrix.of fun i j => zeroVec i * zeroVec j

/-- The state vector `Ũ |0^V⟩` prepared by a circuit of unitaries with the Pauli fault `F` on its
wires (`F` trivial: `U |0^V⟩`). -/
noncomputable def Circuit.stateVec (C : Circuit V) (F : Fault C.depth V) : (V → Fin 2) → ℂ :=
  C.noisyKraus F (fun _ => 0) (fun _ _ => 0) *ᵥ zeroVec

/-- The qubits other than `Q₁, Q₂`. -/
abbrev Rest (Q₁ Q₂ : V) := {v : V // v ≠ Q₁ ∧ v ≠ Q₂}

/-- The basis string that is `b 0` on `Q₁`, `b 1` on `Q₂` and `z` elsewhere. -/
def assemble (Q₁ Q₂ : V) (z : Rest Q₁ Q₂ → Fin 2) (b : Fin 2 → Fin 2) : V → Fin 2 :=
  fun v => if h₁ : v = Q₁ then b 0 else if h₂ : v = Q₂ then b 1 else z ⟨v, h₁, h₂⟩

/-- The (unnormalized) post-measurement state `(I_{Q₁Q₂} ⊗ ⟨z|)|ψ⟩` on `Q₁Q₂` (qubit `0` is `Q₁`). -/
def postState (Q₁ Q₂ : V) (ψ : (V → Fin 2) → ℂ) (z : Rest Q₁ Q₂ → Fin 2) :
    (Fin 2 → Fin 2) → ℂ :=
  fun b => ψ (assemble Q₁ Q₂ z b)

/-- `(A_{Q₁} ⊗ I_{Q₂}) φ` for a two-qubit vector `φ`. -/
def applyFirst (A : Matrix (Fin 2) (Fin 2) ℂ) (φ : (Fin 2 → Fin 2) → ℂ) : (Fin 2 → Fin 2) → ℂ :=
  fun b => ∑ c : Fin 2, A (b 0) c * φ (Function.update b 0 c)

/-- `φ ∝ |Φ⟩`: `φ` is a scalar multiple of the Bell state. -/
def IsPropToBell (φ : (Fin 2 → Fin 2) → ℂ) : Prop := ∃ s : ℂ, φ = s • bellVec

/-- The probability, over the computational-basis outcome `z` of the qubits other than `Q₁, Q₂`
(Born rule for the normalized state `ψ`), that the corrected post-measurement state
`(P(z)_{Q₁} ⊗ I_{Q₂})|ψ(z)⟩` is proportional to `|Φ⟩`. -/
noncomputable def bellSuccessProb (Q₁ Q₂ : V) (P : (Rest Q₁ Q₂ → Fin 2) → Pauli)
    (ψ : (V → Fin 2) → ℂ) : ℝ := by
  classical
  exact ∑ z : Rest Q₁ Q₂ → Fin 2,
    if IsPropToBell (applyFirst (P z).mat (postState Q₁ Q₂ ψ z)) then
      ∑ b, ‖postState Q₁ Q₂ ψ z b‖ ^ 2
    else 0

/-! ### Mixed states: measurement of all qubits but `Q₁, Q₂` and correction -/

/-- `A ⊗ I` on two qubits (qubit `0` first). -/
def corrOp (A : Matrix (Fin 2) (Fin 2) ℂ) : Op (Fin 2) :=
  Matrix.of fun b b' => A (b 0) (b' 0) * (if b 1 = b' 1 then 1 else 0)

/-- The block `(I ⊗ ⟨z|) ρ (I ⊗ |z⟩)` of `ρ` on `Q₁Q₂`. -/
def blockAt (Q₁ Q₂ : V) (z : Rest Q₁ Q₂ → Fin 2) (ρ : Op V) : Op (Fin 2) :=
  Matrix.of fun b b' => ρ (assemble Q₁ Q₂ z b) (assemble Q₁ Q₂ z b')

/-- The state of `Q₁Q₂` after measuring all other qubits of `ρ` in the computational basis and
applying the Pauli correction `P(z)` to `Q₁`, averaged over the outcome `z`:
`Σ_z (P(z)_{Q₁} ⊗ I)(I ⊗ ⟨z|) ρ (I ⊗ |z⟩)(P(z)_{Q₁} ⊗ I)†`. -/
def measureAndCorrect (Q₁ Q₂ : V) (P : (Rest Q₁ Q₂ → Fin 2) → Pauli) (ρ : Op V) : Op (Fin 2) :=
  ∑ z, conj (corrOp (P z).mat) (blockAt Q₁ Q₂ z ρ)

/-- A family of commuting Pauli terms (the terms `S_v` of a commuting stabilizer Hamiltonian
`H = -Σ_v S_v`): every `S_v` is a Hermitian Pauli operator (a Pauli string times a phase with
`S_v² = I`), and the terms commute pairwise. -/
def IsCommutingPauliTerms {ι : Type*} (S : ι → Op V) : Prop :=
  (∀ v, ∃ (P : V → Pauli) (c : ℂ), S v = c • pauliOp P) ∧ (∀ v, (S v)ᴴ = S v) ∧
    (∀ v, S v * S v = 1) ∧ ∀ v w, S v * S w = S w * S v

/-- The Gibbs state `ρ_β = e^{-βH} / tr e^{-βH}`. -/
noncomputable def gibbsState (H : Op V) (β : ℝ) : Op V :=
  (Matrix.trace (NormedSpace.exp ((-(β : ℂ)) • H)))⁻¹ • NormedSpace.exp ((-(β : ℂ)) • H)

/-! ### Output distributions -/

/-- The output distribution `p(z) = ⟨z| C(|0^V⟩⟨0^V|) |z⟩` of a circuit run on `|0^V⟩` and read out
in the computational basis (Eq. (3.1) for a prepare-and-measure circuit). -/
noncomputable def Circuit.outputDist (C : Circuit V) (z : V → Fin 2) : ℝ :=
  (C.channel zeroState z z).re

/-- The output distribution of the noisy execution `F ▷◁ C` on `|0^W⟩` when the measurement record
`x` is post-processed classically (error-free) into the output `dec x`. -/
noncomputable def Circuit.decodedDist {W : Type*} [Fintype W] [DecidableEq W] (C : Circuit W)
    (F : Fault C.depth W) (dec : Record → V → Fin 2) (z : V → Fin 2) : ℝ := by
  classical
  exact ∑ x : C.measLabels → Fin 2,
    if dec (C.extLabels x) = z then (Matrix.trace (C.noisyBranch F x zeroState)).re else 0

/-- The variational (total-variation) distance of two functions on bit strings. -/
noncomputable def tvDist (p q : (V → Fin 2) → ℝ) : ℝ := (1 / 2) * ∑ z, |p z - q z|

/-! ### Gate sets -/

/-- The gate set of Theorem 4.5.2 (the `[[7,1,3]]` construction of Sections 3.3.2, 4.5):
preparation of `|0⟩`, computational-basis measurement, identities, `H`, `S`, `T` and `CNOT`. -/
def Gate.IsUniversalSetGate : Gate V → Prop
  | Gate.idle _ => True
  | Gate.prep _ => True
  | Gate.meas _ _ => True
  | Gate.u1 _ U => U = matH ∨ U = matS ∨ U = matT
  | Gate.u2 _ _ U => U = matCNOT
  | _ => False

/-- A circuit of the form of Section 4.1, steps (ii)–(iv), over the gate set of Theorem 4.5.2:
non-adaptive, preparations only in the first layer, measurements only in the last layer. -/
def Circuit.IsPrepUnitaryMeasureOver (C : Circuit V) : Prop :=
  C.WellFormed ∧ (∀ t, ∀ g ∈ C.layerAt t, g.IsUniversalSetGate) ∧
    (∀ t q, C.IsPrepAt t q → t = 0) ∧ ∀ t q, C.IsMeasAt t q → t + 1 = C.depth

/-- A prepare-and-measure Clifford circuit (Section 3, steps (i)–(iii)): every qubit is prepared in
`|0⟩` in the first layer, one- and two-qubit Clifford unitaries (and identities) are applied, and
every qubit is measured in the computational basis in the last layer. -/
def Circuit.IsPrepMeasureClifford (C : Circuit V) : Prop :=
  C.WellFormed ∧ 2 ≤ C.depth ∧ (∀ g ∈ C.layerAt 0, ∃ q, g = Gate.prep q) ∧
    (∀ g ∈ C.layerAt (C.depth - 1), ∃ q l, g = Gate.meas q l) ∧
    ∀ t, 0 < t → t + 1 < C.depth → ∀ g ∈ C.layerAt t, g.IsCliffordUnitaryGate

end FTOneShotEnt


