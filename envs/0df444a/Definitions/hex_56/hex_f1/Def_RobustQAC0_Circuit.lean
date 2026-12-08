-- Prove2me | Definitions.hex_56.hex_f1.Def_RobustQAC0_Circuit
-- name    : RobustQAC0_Circuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:29.048513+00:00
-- url     : https://prove2.me/theorems/56f1ade1-d238-593f-a361-3ffa8535c088
-- title:
--   Layered quantum circuits: generalized Toffoli $U_{\mathrm{AND}_k}$ ($k\ge1$), the QAC gate set, $\{H\}\cup$Toffoli, $\{H,S\}\cup$Toffoli; depth, size (gates + qubits), unitary
-- statement:
--   The generalized Toffoli gate $U_{\mathrm{AND}_k}$ acts on $k+1$ qubits by $|x_1\dots x_k\rangle|b\rangle\mapsto|x_1\dots x_k\rangle|b\oplus x_1\cdots x_k\rangle$; the generalized Toffoli gates of the paper are $U_{\mathrm{AND}_k}$ for $k\ge1$ ($k=1$ is CNOT). A gate is placed on an ordered tuple of distinct wires of an $n$-qubit register (published `QAlgorithms.GateApp`).
--
--   Gate sets:
--   - **QAC**: every single-qubit unitary together with every $U_{\mathrm{AND}_k}$, $k\ge1$ ("the standard definition of QAC0 allows for arbitrary single-qubit gates");
--   - $\{H\}\cup\{U_{\mathrm{AND}_k}:k\ge1\}$ (Lemmas 7, 8), $H=\tfrac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$;
--   - $\{H,S\}\cup\{U_{\mathrm{AND}_k}:k\ge1\}$ (Theorem 9), $S=\mathrm{diag}(1,i)$.
--
--   A **layer** is a list of gates acting on pairwise disjoint sets of wires; a **layered circuit** $C=M_d\cdots M_1$ is a list of layers, $M_1$ applied first. Its **depth** is the number of layers, its **size** is the number of gates plus the number $n$ of qubits of the register (p. 7: "the total number of gates in $C$ and qubits that $C$ operates on"), and its **unitary** is the product of the embedded gate matrices, the first gate acting first.
--
--   **Formalization Note** The size counts every wire of the register (ancillas included), so the number of ancillas is bounded by the size, as on p. 7. $X$ ($U_{\mathrm{AND}_0}$) is not in any of the gate sets.
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Section 2, pp. 6-7; Section 3, pp. 9-11, 14

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit

/-!
# Layered quantum circuits, generalized Toffoli gates and the gate sets of the paper

Grier, Morris, Wu, *The Robustness of QAC⁰*, arXiv:2610.02154v1, Section 2, pp. 6-7, and
Section 3, pp. 9-11, 14.

* A gate is the published `QAlgorithms.Gate` (a matrix on `arity` qubits) placed on an ordered
  tuple of distinct wires (`QAlgorithms.GateApp`, embedded by `QAlgorithms.embedOp`).
* The generalized Toffoli gate `U_{AND_k}` (p. 6) acts on `k + 1` qubits:
  `|x_1 … x_k⟩|b⟩ ↦ |x_1 … x_k⟩|b ⊕ x_1⋯x_k⟩`; the controls are gate wires `0, …, k − 1`, the
  target is gate wire `k`. The paper's generalized Toffoli gates are `U_{AND_k}` for `k ≥ 1`
  (`k = 1` is CNOT); `k = 0` (which would be `X`) is not one of them.
* A QAC circuit (p. 7) uses arbitrary single-qubit unitaries and generalized Toffoli gates.
  Lemmas 7, 8 use `{H} ∪ {U_{AND_k} : k ≥ 1}`, Theorem 9 uses `{H, S} ∪ {U_{AND_k} : k ≥ 1}`,
  with `H = (1/√2)[[1, 1], [1, −1]]` and `S = diag(1, i)`.
* A circuit of depth `d` is `C = M_d ⋯ M_1`, each `M_i` a product of gates on disjoint sets of
  qubits (p. 7): here a list of layers, head layer first; the depth is the number of layers.
* The size of `C` is "the total number of gates in C and qubits that C operates on" (p. 7):
  here the number of gates plus the number `n` of wires of the register.
-/

namespace RobustQAC0

open QAlgorithms

/-- The matrix of the generalized Toffoli gate `U_{AND_k}` on `k + 1` qubits (p. 6): the `(y, z)`
entry is `1` iff `y` is `z` with bit `k` (the target) XORed with the AND of bits `0, …, k − 1`
(the controls). -/
def uANDMat (k : ℕ) : Matrix (Qubits (k + 1)) (Qubits (k + 1)) ℂ :=
  Matrix.of fun y z =>
    if y = Function.update z (Fin.last k)
        (xor (z (Fin.last k)) (decide (∀ i : Fin k, z i.castSucc = true))) then 1 else 0

/-- The generalized Toffoli gate `U_{AND_k}` as a gate of arity `k + 1` (p. 6). -/
def uAND (k : ℕ) : Gate :=
  ⟨k + 1, uANDMat k⟩

/-- The generalized Toffoli gates of the paper: `U_{AND_k}` for every `k ≥ 1` (p. 6). -/
def toffoliGates : Set Gate :=
  {g | ∃ k : ℕ, 1 ≤ k ∧ g = uAND k}

/-- The gate set of QAC circuits (p. 7): all single-qubit unitaries ("the standard definition of
QAC0 allows for arbitrary single-qubit gates") and all generalized Toffoli gates. -/
def qacGates : Set Gate :=
  {g | ∃ U : Matrix Bool Bool ℂ, U ∈ Matrix.unitaryGroup Bool ℂ ∧ g = Gate.ofMatrix1 U} ∪
    toffoliGates

/-- The gate set `{H} ∪ {U_{AND_k} : k ≥ 1}` of Lemmas 7 and 8 (Hadamard and generalized Toffoli
only; neither `X` nor any other single-qubit gate). -/
noncomputable def hToffoliGates : Set Gate :=
  {Gate.ofMatrix1 hadamard} ∪ toffoliGates

/-- The gate set `{H, S} ∪ {U_{AND_k} : k ≥ 1}` of Theorem 9, `S = diag(1, i)`. -/
noncomputable def hsToffoliGates : Set Gate :=
  {Gate.ofMatrix1 hadamard, Gate.ofMatrix1 phaseS} ∪ toffoliGates

/-- A layer over the gate set `G` on `n` wires (p. 7): gates of `G` acting on pairwise disjoint
sets of wires. The order inside a layer is immaterial (disjoint gates commute). -/
structure Layer (G : Set Gate) (n : ℕ) where
  /-- The gates of the layer, with their wires. -/
  gates : Circuit G n
  /-- Distinct gates of the layer act on disjoint sets of wires. -/
  disjoint : gates.Pairwise (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires))

/-- A layered circuit `C = M_d ⋯ M_1` over the gate set `G` on `n` wires (p. 7): a list of
layers, the head layer `M_1` applied first. -/
abbrev LCircuit (G : Set Gate) (n : ℕ) := List (Layer G n)

/-- The depth of a layered circuit: its number of layers (p. 7). -/
def LCircuit.depth {G : Set Gate} {n : ℕ} (C : LCircuit G n) : ℕ :=
  C.length

/-- The number of gates of a layered circuit. -/
def LCircuit.gateCount {G : Set Gate} {n : ℕ} (C : LCircuit G n) : ℕ :=
  (C.map fun l => l.gates.length).sum

/-- The size of a layered circuit (p. 7): the number of gates plus the number `n` of qubits it
operates on (the whole register, ancillas included). -/
def LCircuit.size {G : Set Gate} {n : ℕ} (C : LCircuit G n) : ℕ :=
  C.gateCount + n

/-- The unitary `M_d ⋯ M_1` of a layered circuit: the product of the embedded gate matrices, the
first gate of the first layer acting first (`QAlgorithms.Circuit.unitary` of the flattened
list). -/
noncomputable def LCircuit.unitary {G : Set Gate} {n : ℕ} (C : LCircuit G n) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  Circuit.unitary (C.map Layer.gates).flatten

/-! ### Sanity checks -/

/-- `U_{AND_1}` is CNOT: it flips the target when the control is `1`. -/
example : uANDMat 1 ![true, true] ![true, false] = 1 := by
  rw [uANDMat, Matrix.of_apply, if_pos]; decide

example : uANDMat 1 ![false, false] ![false, false] = 1 := by
  rw [uANDMat, Matrix.of_apply, if_pos]; decide

/-- With control `0` the target is unchanged, so this entry is `0`. -/
example : uANDMat 1 ![false, true] ![false, false] = 0 := by
  rw [uANDMat, Matrix.of_apply, if_neg]; decide

example : (uAND 2) ∈ toffoliGates := ⟨2, by norm_num, rfl⟩

example : LCircuit.size ([] : LCircuit qacGates 3) = 3 := rfl

end RobustQAC0


