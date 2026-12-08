-- Prove2me | Definitions.hex_4c.hex_94.Def_LinTimeQEC_Protocol
-- name    : LinTimeQEC_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:16.753478+00:00
-- url     : https://prove2.me/theorems/4c94dc9c-b8eb-56b9-a502-2cc0ce34cfef
-- title:
--   Hybrid unencoding/decoding protocols, their costs, and correction of Pauli errors
-- statement:
--   In the code-capacity setting a faultless encoder is followed by a Pauli error $e$ on the $N$ qubits; the receiver runs a faultless **hybrid protocol**: a list of steps, each one of
--   (i) a layer of CNOTs; (ii) a round of X-basis measurements of some qubits and Z-basis measurements of others, outcomes appended to a classical memory; (iii) a classical program (of a classical model) run on the memory, its output appended; (iv) a classically controlled Pauli correction $X_q^{\mathrm{mem}[a]}Z_q^{\mathrm{mem}[b]}$ on listed qubits.
--
--   The state is the residual Pauli frame (error relative to the noiseless run) and the memory: a CNOT layer conjugates the frame, an X-measurement of $q$ returns the frame's $z_q$ and a Z-measurement its $x_q$ (p. 13; Eqs. (25)-(26)), corrections add to the frame, and a failing program aborts the run.
--
--   A protocol is **valid for** the code if its CNOT layers are exactly the encoder's layers in reverse order (the unencoder, p. 14), it measures only X-check qubits in the X basis and Z-check qubits in the Z basis, and no CNOT acts on a qubit after it is measured. (In the noiseless run every measured qubit is then in $|+\rangle$ resp. $|0\rangle$, so the frame semantics is exact.)
--
--   The protocol **corrects all Pauli errors of weight $\le w$** if it is valid and for every Pauli error $e$ with weight $\le w$ the run succeeds and leaves zero residual error on the $K$ message qubits (the message is returned exactly).
--
--   Costs: **quantum gates** = CNOTs + single-qubit measurements + single-qubit corrections; **quantum depth** = number of nonempty quantum steps; **sequential classical cost** = sum of RAM costs; **Boolean size**/**depth** = sums of the circuits' sizes/depths. Token encodings for explicitness.
-- source:
--   arXiv:2603.04543v2, Section 4.1, pp. 14-15, Figures 5-6; Lemmas 4.1-4.2 and Remark 4.2, pp. 17-20

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_d8.hex_b4.Def_LinTimeQEC_Classical
import Definitions.hex_36.hex_f4.Def_LinTimeQEC_Code

set_option autoImplicit false

/-!
The hybrid unencoding/decoding protocol in the code-capacity setting (Wills, Lin, Zhang,
Hsieh, arXiv:2603.04543v2, Section 4.1, pp. 14–15, Figures 5–6; the decoders of Lemmas 4.1
and 4.2, pp. 17–20, which alternate quantum unencoding and classical error reduction,
Remark 4.2).

The state is tracked in the Pauli-frame picture: the residual Pauli error relative to the
noiseless run, plus a classical memory. This is exact for CNOT circuits, Pauli noise, Pauli
corrections and X/Z measurements of qubits that the noiseless run leaves in `|+⟩`/`|0⟩`,
which `ValidFor` guarantees.
-/

namespace LinTimeQEC

/-- One step of a hybrid protocol on `N` qubits with classical programs of type `P`. -/
inductive Step (N : ℕ) (P : Type) where
  /-- Apply a layer of CNOT gates. -/
  | layer (L : Layer N) : Step N P
  /-- Measure the qubits `xs` in the X basis and `zs` in the Z basis (one time step); the
  outcomes are appended to the memory. -/
  | meas (xs zs : List (Fin N)) : Step N P
  /-- Run a classical program on the whole memory and append its output. -/
  | compute (p : P) : Step N P
  /-- Classically controlled Pauli correction: for each `(q, a, b)`, apply
  `X_q^{mem[a]} Z_q^{mem[b]}`. -/
  | correct (cs : List (Fin N × ℕ × ℕ)) : Step N P

/-- A hybrid protocol: a list of steps, executed first to last. -/
abbrev Protocol (N : ℕ) (P : Type) := List (Step N P)

/-- Protocol state: the residual Pauli frame and the classical memory. -/
structure PState (N : ℕ) where
  /-- Residual Pauli error relative to the noiseless run. -/
  frame : Pauli N
  /-- Classical memory (measurement outcomes and computed bits). -/
  mem : List Bool

/-- Execute one step. An X-basis measurement of `q` returns the Z-bit of the frame on `q`
and a Z-basis measurement the X-bit (p. 13; Eqs. (25)–(26)); a classical step fails when its
program fails. -/
def Step.exec (M : ClassicalModel) {N : ℕ} : Step N M.Prog → PState N → Option (PState N)
  | .layer L, s => some ⟨Layer.act L s.frame, s.mem⟩
  | .meas xs zs, s => some ⟨s.frame,
      s.mem ++ xs.map (fun q => decide (s.frame.z q = 1)) ++
        zs.map (fun q => decide (s.frame.x q = 1))⟩
  | .compute p, s => (M.eval p s.mem).map fun out => ⟨s.frame, s.mem ++ out⟩
  | .correct cs, s => some ⟨List.foldl (fun (e : Pauli N) (c : Fin N × ℕ × ℕ) =>
      ⟨Function.update e.x c.1 (e.x c.1 + bitOf (s.mem.getD c.2.1 false)),
       Function.update e.z c.1 (e.z c.1 + bitOf (s.mem.getD c.2.2 false))⟩) s.frame cs, s.mem⟩

/-- Run a protocol. -/
def Protocol.run (M : ClassicalModel) {N : ℕ} (p : Protocol N M.Prog) (s : PState N) :
    Option (PState N) :=
  p.foldlM (fun s st => st.exec M s) s

/-- The CNOT layers of a protocol, in order. -/
def Protocol.layers {N : ℕ} {P : Type} (p : Protocol N P) : Circuit N :=
  p.filterMap fun st => match st with
    | .layer L => some L
    | _ => none

/-- The protocol is a valid unencoding-and-decoding procedure for `Q`: its quantum gates are
the encoding circuit run backwards (the unencoder, p. 14), interleaved with measurements and
Pauli corrections; it measures only X-check qubits in the X basis and Z-check qubits in the
Z basis, and never applies a later CNOT to a qubit it has measured. (In the noiseless run
every measured qubit is then in `|+⟩` resp. `|0⟩` when measured, so the Pauli-frame semantics
of `Step.exec` is exact.) -/
def Protocol.ValidFor (Q : EncodedCode) {P : Type} (p : Protocol Q.N P) : Prop :=
  p.layers = Q.enc.reverse ∧
  ∀ (i : ℕ) (hi : i < p.length) (xs zs : List (Fin Q.N)), p[i] = .meas xs zs →
    (∀ q ∈ xs, ∃ a, Q.xpos a = q) ∧ (∀ q ∈ zs, ∃ a, Q.zpos a = q) ∧
    ∀ (j : ℕ) (hj : j < p.length) (L : Layer Q.N), i < j → p[j] = .layer L →
      ∀ q ∈ xs ++ zs, ¬ Layer.touches L q

/-- `p` decodes `Q` from every Pauli error of weight at most `w`: the protocol is valid, and
for every Pauli error `e` on the `N` qubits after encoding with `|e| ≤ w`, the run succeeds
and leaves zero residual Pauli error on the `K` message qubits, i.e. returns the message
exactly. -/
def CorrectsUpTo (M : ClassicalModel) (Q : EncodedCode) (p : Protocol Q.N M.Prog) (w : ℝ) :
    Prop :=
  Protocol.ValidFor Q p ∧
  ∀ e : Pauli Q.N, (e.weight : ℝ) ≤ w →
    ∃ s, Protocol.run M p ⟨e, []⟩ = some s ∧
      ∀ j, s.frame.x (Q.mpos j) = 0 ∧ s.frame.z (Q.mpos j) = 0

/-- Quantum gate count of a protocol: CNOTs, single-qubit measurements and single-qubit
Pauli corrections. -/
def Protocol.qGates {N : ℕ} {P : Type} (p : Protocol N P) : ℕ :=
  (p.map fun st => match st with
    | .layer L => L.length
    | .meas xs zs => xs.length + zs.length
    | .compute _ => 0
    | .correct cs => cs.length).sum

/-- Quantum depth of a protocol: the number of nonempty quantum time steps (CNOT layers,
measurement rounds and correction rounds). -/
def Protocol.qDepth {N : ℕ} {P : Type} (p : Protocol N P) : ℕ :=
  (p.map fun st => match st with
    | .layer L => if L.isEmpty then 0 else 1
    | .meas xs zs => if xs.isEmpty && zs.isEmpty then 0 else 1
    | .compute _ => 0
    | .correct cs => if cs.isEmpty then 0 else 1).sum

/-- Total classical cost of a protocol for a per-program cost `c`. -/
def Protocol.classCost {N : ℕ} {P : Type} (c : P → ℕ) (p : Protocol N P) : ℕ :=
  (p.map fun st => match st with
    | .compute q => c q
    | _ => 0).sum

/-- Sequential classical cost (RAM): sum over classical steps of program length plus time
budget. -/
def Protocol.seqCost {N : ℕ} (p : Protocol N RAMModel.Prog) : ℕ :=
  Protocol.classCost (fun q : RAMProc => q.cost) p

/-- Parallel classical size: total number of Boolean gates. -/
def Protocol.boolSize {N : ℕ} (p : Protocol N BoolModel.Prog) : ℕ :=
  Protocol.classCost (fun q : BoolCircuit => q.size) p

/-- Parallel classical depth: the classical steps run one after another, so their depths
add up. -/
def Protocol.boolDepth {N : ℕ} (p : Protocol N BoolModel.Prog) : ℕ :=
  Protocol.classCost (fun q : BoolCircuit => q.depth) p

/-- Tokens of a protocol step, given tokens for programs. -/
def Step.tokens {N : ℕ} {P : Type} (ptok : P → List ℕ) : Step N P → List ℕ
  | .layer L => [0, L.length] ++ List.flatMap (fun g : CNOT N => [g.ctrl.val, g.tgt.val]) L
  | .meas xs zs => [1, xs.length, zs.length] ++ xs.map Fin.val ++ zs.map Fin.val
  | .compute p => [2] ++ ptok p
  | .correct cs => [3, cs.length] ++ cs.flatMap fun c => [c.1.val, c.2.1, c.2.2]

/-- Tokens of a protocol. -/
def Protocol.tokens {N : ℕ} {P : Type} (ptok : P → List ℕ) (p : Protocol N P) : List ℕ :=
  [p.length] ++ p.flatMap (Step.tokens ptok)

end LinTimeQEC


