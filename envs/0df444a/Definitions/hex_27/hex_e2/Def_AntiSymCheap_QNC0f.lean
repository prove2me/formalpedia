-- Prove2me | Definitions.hex_27.hex_e2.Def_AntiSymCheap_QNC0f
-- name    : AntiSymCheap_QNC0f
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:06.672207+00:00
-- url     : https://prove2.me/theorems/27e2153d-db1d-5e7e-945a-0a7e3efbaeec
-- title:
--   $\mathsf{QNC}^0_f$ circuits and exact implementations of Algorithm 1
-- statement:
--   $\mathsf{QNC}^0_f$ circuits are published gate-list circuits over all single-qubit unitaries, CNOT and fan-out gates $|b,x_1,\dots,x_t\rangle\mapsto|b,x_1\oplus b,\dots,x_t\oplus b\rangle$ of every arity. The depth is the number of layers of the as-soon-as-possible schedule.
--
--   **Implementation of Algorithm 1** on $k+1$ qudits of dimension $d$, each encoded in $m$ qubits by the binary expansion of its label ($m=\lceil\log_2 d\rceil$ in Lemma 4; the conditions are on encoded inputs). The ancilla is held in unary on $k$ qubits, as in the proof. A flag qubit holds the outcome of the measurement of step 4, and there are $a$ clean work qubits. There are two circuits:
--   - $C_1$ performs steps 1-3 and writes $[\text{ancilla}\ne0]$ into the flag, exactly on every input;
--   - $C_2$ performs the failure correction $U_A(W\otimes I)$ of step 6 and resets the flag, exactly on every input whose ancilla has no $|0\rangle$ component.
-- source:
--   arXiv:2610.06737v1, Lemma 4 and its proof, pp. 10-11

import Mathlib
import Definitions.hex_1b.hex_c4.Def_AntiSymCheap_Algorithms
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit

/-!
# QNC⁰_f circuits and an exact implementation of Algorithm 1

arXiv:2610.06737v1, Lemma 4 and its proof (pp. 10-11).

`QNC⁰_f`: polynomial-size, constant-depth circuits over arbitrary single-qubit unitaries, `CNOT`
and the unbounded fan-out gates `F|b, x_1, …, x_t⟩ = |b, x_1 ⊕ b, …, x_t ⊕ b⟩`. Circuits are the
published `QAlgorithms.Circuit` (gate lists, first gate applied first); the depth is the length
of the longest chain of gates sharing wires (the as-soon-as-possible layering).

A qudit of dimension `d` is an `m`-qubit register, `m = ⌈log₂ d⌉` (binary expansion of the
label; for `d = 2^m` every bit string is a label, otherwise the labels form the code space). The
`(k+1)`-dimensional ancilla of Algorithm 1 is held in unary on `k` qubits (`|0⟩ ↦ |0^k⟩`,
`|i⟩ ↦ |0…1…0⟩` with the `1` at position `i`), as in the proof. A flag qubit receives the
outcome of the two-outcome measurement `{|0⟩⟨0|, 1 − |0⟩⟨0|}` of step 4, which is then a
computational-basis measurement of that one qubit; `a` work qubits start and end in `|0⟩`.
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms

/-- The fan-out gate on `t + 1` qubits: `|b, x_1, …, x_t⟩ ↦ |b, x_1 ⊕ b, …, x_t ⊕ b⟩`. -/
def fanoutGate (t : ℕ) : Gate :=
  ⟨t + 1, Matrix.of fun y z => if y 0 = z 0 ∧ ∀ i : Fin (t + 1), i ≠ 0 → y i = xor (z i) (z 0)
    then 1 else 0⟩

/-- The `QNC⁰_f` gate set: every single-qubit unitary, `CNOT`, and fan-out of every arity. -/
def qnc0fGates : Set Gate :=
  {g | g.arity = 1 ∧ g.IsUnitary} ∪ {Gate.ofMatrix2 cnot} ∪ Set.range fanoutGate

/-- The layer of every wire after the gates of `c` are placed as early as possible: a gate is
placed one layer after the latest layer of its wires. -/
def depthProfile {S : Set Gate} {N : ℕ} (c : Circuit S N) : Fin N → ℕ :=
  c.foldl (fun lv g =>
    let l := 1 + Finset.univ.sup fun a : Fin g.gate.arity => lv (g.wires a)
    fun w => if w ∈ Set.range g.wires then l else lv w) (fun _ => 0)

/-- The depth of a circuit: its number of layers. -/
def circuitDepth {S : Set Gate} {N : ℕ} (c : Circuit S N) : ℕ :=
  Finset.univ.sup (depthProfile c)

/-- Binary encoding of a qudit label of dimension `d` on `m` qubits (used with
`m = ⌈log₂ d⌉`, so that it is injective). -/
def bitsOf (d m : ℕ) (x : Fin d) : Qubits m := fun b => x.val.testBit b.val

/-- Binary encoding of `k + 1` qudits of dimension `d` on `(k+1)·m` qubits. -/
def quditsBits (d m k : ℕ) (x : Cfg d (k + 1)) : Qubits ((k + 1) * m) :=
  fun w => bitsOf d m (x (finProdFinEquiv.symm w).1) (finProdFinEquiv.symm w).2

/-- The unary encoding of the ancilla basis state `|c⟩`, `c ∈ {0, …, k}`, on `k` qubits. -/
def unaryBits (k : ℕ) (c : Fin (k + 1)) : Qubits k := fun i => decide (c.val = i.val + 1)

/-- The wire layout: data `(k+1)m` qubits, unary ancilla `k` qubits, flag `1` qubit, `a` work
qubits. -/
def layout {m k a : ℕ} (x : Qubits ((k + 1) * m)) (u : Qubits k) (f : Bool) (w : Qubits a) :
    Qubits ((k + 1) * m + k + 1 + a) :=
  Fin.append (Fin.append (Fin.append x u) (fun _ : Fin 1 => f)) w

/-- The encoding of an ancilla ⊗ data vector `χ` with the flag set to `f` and clean work
qubits. -/
def embedAncData (d m k a : ℕ) (χ : Fin (k + 1) × Cfg d (k + 1) → ℂ) (f : Bool) :
    Qubits ((k + 1) * m + k + 1 + a) → ℂ :=
  fun y => ∑ c, ∑ x, if y = layout (quditsBits d m k x) (unaryBits k c) f (fun _ => false)
    then χ (c, x) else 0

/-- The tested qudit `k + 1` and the register qudits `1, …, k` of Algorithm 1 on
`(ℂ^d)^{⊗(k+1)}` (`0`-based: `k` and `0, …, k-1`). -/
def alg1Lab (k : ℕ) : Fin k → Fin (k + 1) := Fin.castSucc

/-- `QNC⁰_f` implementation of Algorithm 1 (Lemma 4) for `k + 1` qudits of dimension `d`, each
encoded in `m` qubits, with
`a` work qubits, the ancilla-preparation unitary `W`, and two circuits:
* `C1` performs steps 1-3 and writes the outcome of step 4 into the flag:
  `C1 (|0⟩_anc ⊗ ψ) = enc(P_0 X, flag 0) + enc((1 − P_0) X, flag 1)` with
  `X = (W† ⊗ I) U_A (W ⊗ I)(|0⟩ ⊗ ψ)`, `P_0 = |0⟩⟨0| ⊗ I`, for every `ψ`;
* `C2` performs the failure correction of step 6 and resets the flag:
  `C2 enc(χ, flag 1) = enc(U_A (W ⊗ I) χ, flag 0)` for every `χ` with `(⟨0| ⊗ I)χ = 0`.
Both conditions are on encoded inputs (the qudit code space), and the outputs are encoded too. -/
def IsQNC0fAlg1Impl (d m k a : ℕ) (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (C1 C2 : Circuit qnc0fGates ((k + 1) * m + k + 1 + a)) : Prop :=
  (∀ ψ : Vec d (k + 1),
    let X : Fin (k + 1) × Cfg d (k + 1) → ℂ :=
      fun p => (growthBranch d W (alg1Lab k) (Fin.last k) p.1 *ᵥ ψ) p.2
    C1.unitary *ᵥ embedAncData d m k a (fun p => if p.1 = 0 then ψ p.2 else 0) false =
      embedAncData d m k a (fun p => if p.1 = 0 then X p else 0) false +
        embedAncData d m k a (fun p => if p.1 = 0 then 0 else X p) true) ∧
  (∀ χ : Fin (k + 1) × Cfg d (k + 1) → ℂ, (∀ x, χ (0, x) = 0) →
    C2.unitary *ᵥ embedAncData d m k a χ true =
      embedAncData d m k a (fun p => (ctrlBlock d (alg1Lab k) (Fin.last k) p.1 *ᵥ
        (∑ b, W p.1 b • fun x => χ (b, x))) p.2) false)

end AntiSymCheap


