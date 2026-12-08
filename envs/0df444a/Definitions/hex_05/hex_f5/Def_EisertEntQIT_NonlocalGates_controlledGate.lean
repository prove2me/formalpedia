-- Prove2me | Definitions.hex_05.hex_f5.Def_EisertEntQIT_NonlocalGates_controlledGate
-- name    : EisertEntQIT_NonlocalGates_controlledGate
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:05:37.045011+00:00
-- url     : https://prove2.me/theorems/05f5a3b3-19ff-5949-a31d-fb03a295166a
-- title:
--   Quantum gates of Chapter 4: Hadamard, σ_z, NOT, the N-node control-U gate Λ_N(U), CNOT, Toffoli and the state swapper (Eqs. (4.2)–(4.8), Fig. 4.4)
-- statement:
--   Every node holds one qubit $\mathbb C^2$ with basis $\{|0\rangle,|1\rangle\}$. A gate on the qubits of a finite set of parties $\iota$ is a matrix indexed by the basis states $x:\iota\to\{0,1\}$, rows = output, columns = input.
--
--   * Hadamard $|0\rangle\mapsto(|0\rangle+|1\rangle)/\sqrt2$, $|1\rangle\mapsto(|0\rangle-|1\rangle)/\sqrt2$ (4.2); $\sigma_z$: $|0\rangle\mapsto|0\rangle$, $|1\rangle\mapsto-|1\rangle$ (4.3); NOT $=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ (4.8).
--   * The **control-$U$ gate** $\Lambda(U)$ with target party $t$ and every other party holding a control qubit, for a $2\times2$ matrix $U=(u_{ij})$: if every control bit is $1$ it applies $U$ to the target qubit, $|x,y\rangle\mapsto\sum_z u_{zy}|x,z\rangle$; otherwise it acts as the identity (Eqs. (4.6)–(4.7)).
--   * **CNOT** $|e\rangle_A|f\rangle_B\mapsto|e\rangle_A|e\oplus f\rangle_B$ (4.4) is $\Lambda_2(\mathrm{NOT})$ with Alice (party 0) holding the control and Bob (party 1) the target; the **Toffoli gate** is $\Lambda_3(\mathrm{NOT})$ with control qubits at parties 0, 1 and the target at party 2 (p. 79).
--   * The **state swapper** maps $|\psi\rangle_A\otimes|\varphi\rangle_B\mapsto|\varphi\rangle_A\otimes|\psi\rangle_B$, i.e. $|a,b\rangle\mapsto|b,a\rangle$ (p. 81, Fig. 4.4).
--
--   **Formalization Note** Basis states are functions `ι → Fin 2` rather than lexicographically ordered integers; this changes no gate. Eq. (4.6) writes the action on the target as $u_{y0}|\dots,0\rangle+u_{y1}|\dots,1\rangle$, which is the transpose of the matrix block $\begin{pmatrix}u_{00}&u_{01}\\u_{10}&u_{11}\end{pmatrix}$ displayed in Eq. (4.7) in the stated lexicographic basis; `controlledGate` follows the matrix form (4.7), so the block is $U$ itself. For the NOT matrix of (4.8), the only $U$ the CNOT and Toffoli use, the two readings coincide, and since $U^{T}$ is unitary whenever $U$ is, statements quantified over all unitary $U$ are unaffected.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, §4.2, Eqs. (4.2)–(4.8), pp. 78–79; Fig. 4.4, p. 82

import Mathlib

open Matrix

namespace EisertEntQIT.NonlocalGates

/-!
# Quantum gates of Chapter 4 (Eqs. (4.2)–(4.8))

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, §4.2,
pp. 78–79.

Every node holds one qubit `ℂ²` with computational basis `{|0⟩, |1⟩}` (`Fin 2`). A gate on the
qubits of the parties `ι` is a matrix indexed by the basis states `x : ι → Fin 2`
(`x p` is the bit of party `p`'s qubit); row index = output, column index = input, so
`G |y⟩ = Σ_x G x y |x⟩`. Indexing by functions instead of lexicographically ordered integers
changes no gate.
-/

/-- Eq. (4.2): the Hadamard gate `|0⟩ ↦ (|0⟩ + |1⟩)/√2`, `|1⟩ ↦ (|0⟩ − |1⟩)/√2`. -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; 1, -1]

/-- Eq. (4.3): the `σ_z` operation `|0⟩ ↦ |0⟩`, `|1⟩ ↦ −|1⟩`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The NOT operation `|0⟩ ↦ |1⟩`, `|1⟩ ↦ |0⟩`: the matrix `U` of Eq. (4.8). -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Eqs. (4.6)–(4.7): the control-`U` gate `Λ(U)` on the qubits of the parties `ι`, with target
party `t` and every other party holding a control qubit. If every control bit is `1` it applies the
`2 × 2` matrix `U = (u_ij)` to the target, `|x, y⟩ ↦ Σ_z u_{z y} |x, z⟩` (the block `U` of the
matrix form (4.7)); otherwise it is the identity. -/
def controlledGate {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  fun x y =>
    if ∀ i, i ≠ t → x i = y i then
      (if ∀ i, i ≠ t → y i = 1 then U (x t) (y t) else if x t = y t then 1 else 0)
    else 0

/-- Eq. (4.4): the quantum CNOT gate `|e⟩_A |f⟩_B ↦ |e⟩_A |e ⊕ f⟩_B` on `ℂ² ⊗ ℂ²`, with party `0`
(Alice, control qubit) and party `1` (Bob, target qubit); it is `Λ₂(U)` for the `U` of Eq. (4.8). -/
def cnot : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  controlledGate (1 : Fin 2) pauliX

/-- The three-party quantum Toffoli gate `Λ₃(U)` with the `U` of Eq. (4.8) (p. 79): parties `0`
(Alice) and `1` (Bob) hold the control qubits, party `2` (Charles) the target. -/
def toffoli : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  controlledGate (2 : Fin 3) pauliX

/-- The state swapper (p. 81, Fig. 4.4): `|ψ⟩_A ⊗ |φ⟩_B ↦ |φ⟩_A ⊗ |ψ⟩_B`, i.e.
`|a, b⟩ ↦ |b, a⟩` on the qubits of party `0` (Alice) and party `1` (Bob). -/
def swapGate : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  fun x y => if x 0 = y 1 ∧ x 1 = y 0 then 1 else 0

end EisertEntQIT.NonlocalGates


