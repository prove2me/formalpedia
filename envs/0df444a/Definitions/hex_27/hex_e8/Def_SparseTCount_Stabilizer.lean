-- Prove2me | Definitions.hex_27.hex_e8.Def_SparseTCount_Stabilizer
-- name    : SparseTCount_Stabilizer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:30.276104+00:00
-- url     : https://prove2.me/theorems/27e888ee-663a-5f31-b5c2-1f294803af7a
-- title:
--   Paulis, Clifford unitaries, the magic state $|T\rangle$ and Pauli-postselection normal forms
-- statement:
--   On $q$ qubits:
--
--   1. A **phaseless Pauli string** $\sigma_s=\bigotimes_j\sigma_{s_j}$ with $\sigma_{s_j}\in\{I,X,Y,Z\}$; a **Pauli** is $i^k\sigma_s$; a **Hermitian Pauli** is $\pm\sigma_s$.
--   2. A **Clifford unitary** is a unitary $C$ such that $CPC^\dagger$ is a Pauli for every Pauli $P$.
--   3. The **magic state** is $|T\rangle=T|+\rangle=(|0\rangle+e^{i\pi/4}|1\rangle)/\sqrt2$ (p. 10).
--   4. For Hermitian Paulis $P_1,\dots,P_t$ on $n+t$ qubits, the **postselection normal form** applies $(I+P_t)\cdots(I+P_1)$ ($P_1$ first) to $|0^n\rangle|T\rangle^{\otimes t}$, followed by a Clifford unitary $C$:
--   $$C(I+P_t)\cdots(I+P_1)\big(|0^n\rangle|T\rangle^{\otimes t}\big).$$
--
--   These objects express Corollary 2.4, the counting tool behind every lower bound of the paper.
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Section 2.1 (pp. 10–11), Lemma 2.3 and Corollary 2.4 (p. 11)

import Mathlib
import Definitions.hex_f6.hex_b3.Def_SparseTCount_Circuits

namespace SparseTCount

open QAlgorithms
open scoped Matrix

/-!
# Paulis, Clifford unitaries, the magic state and the postselection normal form
(arXiv:2607.28260v2, §2.1, pp. 10–11)
-/

/-- The one-qubit Paulis `I, X, Y, Z`, indexed by `0, 1, 2, 3`. -/
noncomputable def pauli1 : Fin 4 → Matrix Bool Bool ℂ := ![1, pauliX, pauliY, pauliZ]

/-- The phaseless Pauli string `σ_s = ⊗_j σ_{s_j}` on `q` qubits. -/
noncomputable def pauliString {q : ℕ} (s : Fin q → Fin 4) : Matrix (Qubits q) (Qubits q) ℂ :=
  Matrix.of fun y z => ∏ j, pauli1 (s j) (y j) (z j)

/-- An element `i^k σ_s` of the `q`-qubit Pauli group. -/
def IsPauli {q : ℕ} (P : Matrix (Qubits q) (Qubits q) ℂ) : Prop :=
  ∃ (k : ℕ) (s : Fin q → Fin 4), P = (Complex.I ^ k) • pauliString s

/-- A Hermitian Pauli `± σ_s` (p. 11). -/
def IsHermPauli {q : ℕ} (P : Matrix (Qubits q) (Qubits q) ℂ) : Prop :=
  ∃ s : Fin q → Fin 4, P = pauliString s ∨ P = -pauliString s

/-- A `q`-qubit Clifford unitary: a unitary `C` with `C P C†` in the Pauli group for every Pauli
`P` (the normalizer of the Pauli group; global phases included). -/
def IsClifford {q : ℕ} (C : Matrix (Qubits q) (Qubits q) ℂ) : Prop :=
  C ∈ Matrix.unitaryGroup (Qubits q) ℂ ∧ ∀ P, IsPauli P → IsPauli (C * P * Cᴴ)

/-- The single-qubit magic state `|T⟩ = T|+⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2` (p. 10). -/
noncomputable def magicT : Bool → ℂ := fun b =>
  if b then Complex.exp (Complex.I * Real.pi / 4) / (Real.sqrt 2 : ℂ) else 1 / (Real.sqrt 2 : ℂ)

/-- The input `|0^n⟩|T⟩^{⊗t}` of the postselection normal form, on `n + t` qubits. -/
noncomputable def normalFormInput (n t : ℕ) : Qubits (n + t) → ℂ := fun y =>
  if ∀ i : Fin n, y (Fin.castAdd t i) = false then ∏ j : Fin t, magicT (y (Fin.natAdd n j)) else 0

/-- The product `(I + P_t) ⋯ (I + P_1)` of Pauli postselections (`P_1 = P 0` acts first). -/
def postselProd {q t : ℕ} (P : Fin t → Matrix (Qubits q) (Qubits q) ℂ) :
    Matrix (Qubits q) (Qubits q) ℂ :=
  (List.ofFn fun i => 1 + P i).reverse.prod

end SparseTCount


