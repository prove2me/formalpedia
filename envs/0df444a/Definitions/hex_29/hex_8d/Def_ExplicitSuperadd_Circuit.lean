-- Prove2me | Definitions.hex_29.hex_8d.Def_ExplicitSuperadd_Circuit
-- name    : ExplicitSuperadd_Circuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:07.176091+00:00
-- url     : https://prove2.me/theorems/298d313d-a7a1-59be-8eb7-6567f30be2ea
-- title:
--   Measurement-and-feedforward circuit: $U_H$ (5), ancilla measurement, Hadamard label register, controlled $U_I$, $D^m_E$, mixed-unitary dilation, Clifford operators
-- statement:
--   - $U_H=\begin{pmatrix}H&-G\\G&H\end{pmatrix}$ on $\mathbb C^n\otimes\mathbb C^2$ (Eq. (5)), the block in ancilla row $\alpha$ and column $\beta$; $\rho\otimes|0\rangle\langle0|$; the unnormalized post-measurement system state of outcome $m$ after a unitary $V$: $(I\otimes\langle m|)V\sigma V^\dagger(I\otimes|m\rangle)$.
--   - The Hadamard gate, $H^{\otimes\ell}$, and $|+\rangle_E=H^{\otimes\ell}|0\cdots0\rangle$ on the label register of $\ell$ qubits ($k=2^\ell$ labels = $\ell$-bit strings).
--   - The controlled unitary $\sum_I|I\rangle\langle I|_E\otimes U_I$ and the label circuit $\sigma\mapsto\operatorname{Tr}_S[cU(|+\rangle\langle+|_E\otimes\sigma)cU^\dagger]$ (Fig. 1).
--   - The uniform mixed-unitary channel $\rho\mapsto\frac1k\sum_IU_I\rho U_I^\dagger$, its Stinespring isometry $V=\sum_Ik^{-1/2}U_I\otimes|I\rangle$, and the partial trace over the system.
--   - The feedforward maps $D^0_E=\mathrm{id}$, $D^1_E(X)=\operatorname{Tr}(X)I/k$.
--   - Generalized Pauli operators on $\mathbb C^Q$: $X|x\rangle=|x+1\rangle$, $Z|x\rangle=\omega^x|x\rangle$, $\omega=e^{2\pi i/Q}$, and $X^{a}Z^{b}\otimes X^{a'}Z^{b'}$ on $\mathbb C^Q\otimes\mathbb C^Q$; a **Clifford operator** (relative to them, ref. [28]) is a unitary whose conjugation maps every generalized Pauli operator to a generalized Pauli operator up to a phase.
--
--   **Formalization Note** $\mathbb C^n\otimes\mathbb C^2$ is indexed by pairs (system, ancilla), so no block ordering convention is needed. Exponents of $X,Z$ are residues mod $Q$ taken as $0,\dots,Q-1$.
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Abstract and Eqs. (3)-(5), Fig. 1, pp. 1-3 (PDF 1-3)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel

/-!
# The measurement-and-feedforward circuit and generalized Pauli operators

H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2: Eqs. (3)-(5), Fig. 1 (pp. 2-3), and the
Clifford remark on p. 2 (generalized Pauli operators, ref. [28]).

The system is `ℂ^ι`; the measurement ancilla is `ℂ²` (`Fin 2`), so `ℂ^n ⊗ ℂ²` is indexed by
`ι × Fin 2`; the label register `E` of `ℓ` qubits is indexed by `Fin ℓ → Fin 2` (`k = 2^ℓ`).
-/

noncomputable section

namespace ExplicitSuperadd

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `U_H = [[H, −G], [G, H]]` (Eq. (5)) on `ℂ^n ⊗ ℂ²`: the block in ancilla row `α`, column `β`
is `![![H, -G], ![G, H]] α β`. -/
def uH (H G : Matrix ι ι ℂ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  fun x y => (![![H, -G], ![G, H]] : Fin 2 → Fin 2 → Matrix ι ι ℂ) x.2 y.2 x.1 y.1

/-- `ρ ⊗ |0⟩⟨0|` (the ancilla qubit prepared in `|0⟩`). -/
def withAncilla0 (ρ : Matrix ι ι ℂ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  fun x y => if x.2 = 0 ∧ y.2 = 0 then ρ x.1 y.1 else 0

/-- The unnormalized post-measurement system state for outcome `m` of the computational-basis
measurement of the ancilla after the unitary `V`: `(I ⊗ ⟨m|) V σ V† (I ⊗ |m⟩)`. -/
def postMeas (V : Matrix (ι × Fin 2) (ι × Fin 2) ℂ) (σ : Matrix (ι × Fin 2) (ι × Fin 2) ℂ)
    (m : Fin 2) : Matrix ι ι ℂ :=
  fun a b => (V * σ * Vᴴ) (a, m) (b, m)

/-- The one-qubit Hadamard gate `(1/√2) [[1, 1], [1, −1]]`. -/
def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  fun x y => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if x = 1 ∧ y = 1 then -1 else 1)

/-- `H^{⊗ℓ}` on `ℓ` qubits. -/
def hadamardPow (ℓ : ℕ) : Matrix (Fin ℓ → Fin 2) (Fin ℓ → Fin 2) ℂ :=
  fun x y => ∏ t, hadamard (x t) (y t)

/-- `|+⟩_E = H^{⊗ℓ} |0…0⟩`: the Hadamard gates applied to `|0⟩` on `ℓ` qubits. -/
def plusVec (ℓ : ℕ) : (Fin ℓ → Fin 2) → ℂ :=
  (hadamardPow ℓ).mulVec (Pi.single (fun _ => 0) 1)

/-- `|+⟩⟨+|_E ⊗ σ` on `E ⊗ S`. -/
def plusTensor (ℓ : ℕ) (σ : Matrix ι ι ℂ) :
    Matrix ((Fin ℓ → Fin 2) × ι) ((Fin ℓ → Fin 2) × ι) ℂ :=
  fun x y => plusVec ℓ x.1 * star (plusVec ℓ y.1) * σ x.2 y.2

/-- The controlled unitary `∑_I |I⟩⟨I|_E ⊗ U_I` on `E ⊗ S` ("apply `U_I` to the system conditional
on the label `I`"). -/
def ctrlU {E : Type*} [DecidableEq E] (U : E → Matrix ι ι ℂ) : Matrix (E × ι) (E × ι) ℂ :=
  fun x y => if x.1 = y.1 then U x.1 x.2 y.2 else 0

/-- The label-register circuit of Fig. 1: prepare `|+⟩_E`, apply `∑_I |I⟩⟨I| ⊗ U_I`, discard the
system: `σ ↦ Tr_S[cU (|+⟩⟨+|_E ⊗ σ) cU†]`. -/
def labelCircuit {ℓ : ℕ} (U : (Fin ℓ → Fin 2) → Matrix ι ι ℂ) (σ : Matrix ι ι ℂ) :
    Matrix (Fin ℓ → Fin 2) (Fin ℓ → Fin 2) ℂ :=
  fun e e' => ∑ a, (ctrlU U * plusTensor ℓ σ * (ctrlU U)ᴴ) (e, a) (e', a)

/-- The uniform mixed-unitary channel `ρ ↦ (1/k) ∑_I U_I ρ U_I†`. -/
def mixedUnitary {E : Type*} [Fintype E] (U : E → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (Fintype.card E : ℂ)⁻¹ • ∑ I, U I * ρ * (U I)ᴴ

/-- Its Stinespring isometry `V = ∑_I k^{-1/2} U_I ⊗ |I⟩ : ℂ^n → ℂ^n ⊗ ℂ^k` (system first,
environment = label second). -/
def stineV {E : Type*} [Fintype E] (U : E → Matrix ι ι ℂ) : Matrix (ι × E) ι ℂ :=
  fun x a => ((Real.sqrt (Fintype.card E) : ℝ) : ℂ)⁻¹ * U x.2 x.1 a

/-- The partial trace over the first (system) factor: `(Tr_S X)_{IJ} = ∑_a X_{(a,I),(a,J)}`. -/
def ptraceSys {E : Type*} (X : Matrix (ι × E) (ι × E) ℂ) : Matrix E E ℂ :=
  fun I J => ∑ a, X (a, I) (a, J)

/-- The feedforward map `D^m_E`: `D^0_E = id`, `D^1_E(X) = Tr(X) I/k` (completely depolarizing). -/
def depol {E : Type*} [Fintype E] [DecidableEq E] (m : Fin 2) (X : Matrix E E ℂ) :
    Matrix E E ℂ :=
  if m = 0 then X else X.trace • ((Fintype.card E : ℂ)⁻¹ • (1 : Matrix E E ℂ))

/-- The generalized Pauli shift `X|x⟩ = |x + 1⟩` on `ℂ^Q`. -/
def weylX (Q : ℕ) : Matrix (ZMod Q) (ZMod Q) ℂ :=
  fun x y => if x = y + 1 then 1 else 0

/-- The generalized Pauli clock `Z|x⟩ = ω^x |x⟩`, `ω = e^{2πi/Q}`. -/
def weylZ (Q : ℕ) [NeZero Q] : Matrix (ZMod Q) (ZMod Q) ℂ :=
  Matrix.diagonal fun x => Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (Q : ℂ))

/-- The generalized Pauli operator `X^a Z^b ⊗ X^{a'} Z^{b'}` on `ℂ^Q ⊗ ℂ^Q`, for
`a = (a, a')`, `b = (b, b') ∈ (ℤ/Q)²`. -/
def pauli2 (Q : ℕ) [NeZero Q] (a b : ZMod Q × ZMod Q) :
    Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ :=
  fun x y => (weylX Q ^ a.1.val * weylZ Q ^ b.1.val) x.1 y.1 *
    (weylX Q ^ a.2.val * weylZ Q ^ b.2.val) x.2 y.2

/-- `U` is a Clifford operator on `ℂ^Q ⊗ ℂ^Q` relative to the generalized Pauli operators: `U` is
unitary and conjugation by `U` maps every generalized Pauli operator to a generalized Pauli
operator up to a phase. -/
def IsClifford2 (Q : ℕ) [NeZero Q] (U : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (ZMod Q × ZMod Q) ℂ ∧
  ∀ a b : ZMod Q × ZMod Q, ∃ (c : ℂ) (a' b' : ZMod Q × ZMod Q),
    ‖c‖ = 1 ∧ U * pauli2 Q a b * Uᴴ = c • pauli2 Q a' b'

end ExplicitSuperadd


