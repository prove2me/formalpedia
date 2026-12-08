-- Prove2me | Definitions.hex_b0.hex_b9.Def_MegaQuOpDecoder_PauliString
-- name    : MegaQuOpDecoder_PauliString
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:44.251585+00:00
-- url     : https://prove2.me/theorems/b0b9dce6-f196-5783-8757-9800fb6fd1af
-- title:
--   Phaseless $k$-qubit Pauli operators and the nontrivial ones
-- statement:
--   The single-qubit Pauli matrices are
--   $$I=\begin{pmatrix}1&0\\0&1\end{pmatrix},\quad X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad Y=\begin{pmatrix}0&-i\\i&0\end{pmatrix},\quad Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.$$
--   For $k\in\mathbb N$ and $\sigma:\{0,\dots,k-1\}\to\{I,X,Y,Z\}$ the **Pauli string** $P_\sigma=P_{\sigma(0)}\otimes\cdots\otimes P_{\sigma(k-1)}$ is the $2^k\times2^k$ complex matrix with entries $\langle a|P_\sigma|b\rangle=\prod_i\langle a_i|P_{\sigma(i)}|b_i\rangle$ for bit strings $a,b\in\{0,1\}^k$. Taking each factor with its standard phase is the usual choice of representative modulo phase.
--
--   The **nontrivial $k$-qubit Pauli operators (modulo phase)** form the set of matrices $\{P_\sigma\}\setminus\{I^{\otimes k}\}$.
--
--   **Formalization Note** The set is a set of matrices, not of labels $\sigma$, so counting it requires that distinct labels give distinct matrices. Logical Pauli operators of a block encoding $k$ logical qubits are identified with $k$-qubit Pauli operators on the logical qubits.
-- source:
--   Ye, Maksymov, Delfosse, arXiv:2608.25027v2, Sec. III B, p. 5 (lookup table of nontrivial logical Pauli operators); Sec. II A, p. 2 (Q70 encodes six logical qubits, Q54 two)

import Mathlib

set_option autoImplicit false

/-!
Phaseless `k`-qubit Pauli operators (Ye, Maksymov, Delfosse, arXiv:2608.25027v2, Sec. III B,
p. 5): the tensor products `P₁ ⊗ ⋯ ⊗ P_k` with every `Pᵢ ∈ {I, X, Y, Z}`, as complex matrices on
`(ℂ²)^{⊗k}` (rows and columns indexed by bit strings `Fin k → Fin 2`). Taking each factor with
its standard phase (`X, Y, Z` Hermitian) is the usual "modulo phase" representative.
-/

namespace MegaQuOpDecoder

/-- The single-qubit identity. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]

/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `Y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The single-qubit Paulis indexed by `Fin 4`: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/
def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliI, pauliX, pauliY, pauliZ]

/-- The `k`-fold tensor product `P_{σ 0} ⊗ ⋯ ⊗ P_{σ (k-1)}`, as the matrix with entries
`⟨a| P |b⟩ = ∏ i, ⟨a i| P_{σ i} |b i⟩` on bit strings `a b : Fin k → Fin 2`. -/
def pauliString {k : ℕ} (σ : Fin k → Fin 4) : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ :=
  Matrix.of fun a b => ∏ i, pauli1 (σ i) (a i) (b i)

/-- The nontrivial `k`-qubit Pauli operators modulo phase: the set of all phaseless tensor
products of `I, X, Y, Z`, as matrices, other than `I^{⊗k}`. -/
def nontrivialPaulis (k : ℕ) : Set (Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) :=
  Set.range (pauliString (k := k)) \ {pauliString (fun _ => (0 : Fin 4))}

end MegaQuOpDecoder


