-- Prove2me | Definitions.hex_81.hex_a8.Def_PerfCompQPS_Interactive
-- name    : PerfCompQPS_Interactive
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:09.025752+00:00
-- url     : https://prove2.me/theorems/81a8a9e2-10ea-572e-8b88-2839e466f669
-- title:
--   m-message quantum interactive proof systems (verifiers over a gate set, partial-isometry provers of any finite dimension), acceptance probability, preparation circuits, and QIP(2)[c, s]
-- statement:
--   An **interactive verifier** over a gate set $G$ with $m=2\ell$ messages consists of a register of $n=|\mathsf M|+|\mathsf W|$ qubits (message register $\mathsf M$ = the first wires, private register $\mathsf W$ = the rest), circuits $V_1,\dots,V_{\ell+1}$ over $G$ on these $n$ qubits, and an output wire. A **prover** consists of a private register with any finite basis $P$, an initial unit vector $|\chi\rangle$ on $P$, and partial isometries $P_1,\dots,P_\ell$ on $\mathsf M\otimes P$ ($A A^\dagger A=A$). Starting from $|\bar0\rangle_{\mathsf{MW}}|\chi\rangle$ the verifier and the prover alternately apply $V_1,P_1,V_2,\dots,P_\ell,V_{\ell+1}$ (each acting as the identity on the other party's private register); the **terminal state** is the resulting (possibly subnormalized) vector, and the **acceptance probability** is the squared norm of its component with output wire $1$. The state just before $V_{\ell+1}$ is the **pre-final state**.
--
--   - `AcceptsWith c`: some prover is accepted with probability $\ge c$; `AcceptsExactly p`: some prover with probability exactly $p$; `AcceptsAllAtMost s`: every prover with probability $\le s$.
--   - A **preparation circuit** on $n$ qubits is a circuit over $G$ on $n$ qubits and some ancillas; it prepares the vector $(I\otimes\langle\bar0|)\,C\,|\bar0\rangle$. It is **accepted with certainty** by $V$ when this vector is a unit vector with no component on output value $0$.
--   - `eprVec z z'`: $|\Phi^+\rangle=(|00\rangle+|11\rangle)/\sqrt2$ on wires $z\neq z'$, $|0\rangle$ on all other wires.
--   - **Codes**: self-delimiting binary codes of verifiers and preparation circuits, every number in unary.
--   - $\mathrm{QIP}(2)[c,s]$ over $G$: promise problems for which a polynomial-time machine maps every input $x$ to the code of a verifier $V_x$ with $\ell=1$ (two messages) such that yes inputs have a prover accepted with probability $\ge c$ and on no inputs every prover is accepted with probability $\le s$.
--
--   **Formalization Note** Register sizes that change along the interaction are padded to one fixed width (the paper's footnote 12); intermediate verifier measurements are deferred to the single final measurement of an output wire (the verifier's actions are unitary circuits). The prover's private dimension is arbitrary and chosen by the prover; partial isometries include unitaries.
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Section 1, pp. 1-2; Section 2.1, pp. 9-10; footnotes 11-12, pp. 13-14

import Definitions.hex_f9.hex_f4.Def_PerfCompQPS_Gates

open Matrix

/-!
# Quantum interactive proof systems with `m = 2ℓ` messages, and the class `QIP(2)[c, s]`

Liu and Vidick, arXiv:2609.15926v3, §1 (pp. 1-2) and §2.1 (pp. 9-10): an `m(|x|)`-message quantum
proof system with `m = 2ℓ`, verifier actions `V₁, …, V_{ℓ+1}` and prover actions `P₁, …, P_ℓ`, applied
alternately, the last message received by the verifier; completeness `c` (some prover is accepted
with probability at least `c` on yes inputs) and soundness `s` (every prover is accepted with
probability at most `s` on no inputs); prover actions may be partial isometries (footnote 11, p. 13).

Model. The verifier holds a register of `msgQubits + privQubits` qubits, initialized to `|0̄⟩`:
wires `0, …, msgQubits - 1` are the message register `M`, the others its private register `W`
(register sizes that vary along the interaction are padded to a fixed width, as in footnote 12,
p. 14). Each verifier action is a circuit over the gate set `G`; the final measurement measures the
designated output wire (value `1` = accept). A prover is any finite-dimensional private register
`P` (a finite type), any initial unit vector on `P`, and for each of its `ℓ` turns any partial
isometry on `M ⊗ P`. The verifier and the prover never act on each other's private registers.
-/

namespace PerfCompQPS

open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat PolyTimeComputable PromiseProblem)

/-- A quantum interactive verifier over `G` with `2 * rounds` messages: `rounds + 1` circuits
`V₁, …, V_{ℓ+1}` (`circuits 0, …, circuits rounds`) on a register of `msgQubits + privQubits` qubits
and an output wire. -/
structure IPVerifier (G : GateSet) where
  /-- `ℓ`, the number of prover actions; the system has `m = 2ℓ` messages. -/
  rounds : ℕ
  /-- The number of qubits of the message register `M` (wires `0, …, msgQubits - 1`). -/
  msgQubits : ℕ
  /-- The number of qubits of the verifier's private register `W`. -/
  privQubits : ℕ
  /-- The verifier's actions `V_{j+1}` as circuits over `G` (head of each list acts first). -/
  circuits : Fin (rounds + 1) → List (Instr G (msgQubits + privQubits))
  /-- The output wire measured at the end; value `1` (`true`) is acceptance. -/
  output : Fin (msgQubits + privQubits)

namespace IPVerifier

variable {G : GateSet} (V : IPVerifier G)

/-- Computational basis of the verifier's whole register `(M, W)`. -/
abbrev Wire := Basis (V.msgQubits + V.privQubits)

/-- Computational basis of the message register `M`. -/
abbrev Msg := Basis V.msgQubits

/-- Computational basis of the private register `W`. -/
abbrev Priv := Basis V.privQubits

/-- The message part of a basis state of `(M, W)`. -/
def msgPart (w : V.Wire) : V.Msg := fun i => w (Fin.castAdd V.privQubits i)

/-- The private part of a basis state of `(M, W)`. -/
def privPart (w : V.Wire) : V.Priv := fun i => w (Fin.natAdd V.msgQubits i)

/-- Self-delimiting binary code of the verifier: `ℓ`, the register sizes, the output wire (all in
unary) and the `ℓ + 1` circuits. -/
def encode : Str :=
  encNat V.rounds ++ encNat V.msgQubits ++ encNat V.privQubits ++ encNat V.output.val ++
    (List.ofFn fun j => encodeGates (V.circuits j)).flatten

/-- The verifier's circuit `j` acting on `(M, W) ⊗ P`, as `U ⊗ I_P`. -/
noncomputable def liftV (P : Type) [Fintype P] [DecidableEq P] (U : Matrix V.Wire V.Wire ℂ) :
    Matrix (V.Wire × P) (V.Wire × P) ℂ :=
  Matrix.of fun a b => U a.1 b.1 * (if a.2 = b.2 then 1 else 0)

/-- A prover action `A` on `M ⊗ P` acting on `(M, W) ⊗ P`, as `A ⊗ I_W`. -/
def liftP {P : Type} [Fintype P] [DecidableEq P] (A : Matrix (V.Msg × P) (V.Msg × P) ℂ) :
    Matrix (V.Wire × P) (V.Wire × P) ℂ :=
  Matrix.of fun a b =>
    if V.privPart a.1 = V.privPart b.1 then A (V.msgPart a.1, a.2) (V.msgPart b.1, b.2) else 0

end IPVerifier

/-- A prover for `V`: a private register with basis `P` (any finite type), an initial unit vector
`|χ⟩` on `P`, and for each of its `ℓ` turns a partial isometry (`A A† A = A`) on `M ⊗ P`. -/
structure Prover {G : GateSet} (V : IPVerifier G) (P : Type) [Fintype P] [DecidableEq P] where
  /-- The initial state `|χ⟩` of the prover's private register. -/
  init : P → ℂ
  /-- `|χ⟩` is a unit vector. -/
  init_unit : ∑ q, ‖init q‖ ^ 2 = 1
  /-- The prover's `j`-th action `P_{j+1}` on `M ⊗ P`. -/
  action : Fin V.rounds → Matrix (V.Msg × P) (V.Msg × P) ℂ
  /-- Each action is a partial isometry. -/
  partialIsometry : ∀ j, action j * (action j)ᴴ * action j = action j

namespace Prover

variable {G : GateSet} {V : IPVerifier G} {P : Type} [Fintype P] [DecidableEq P]
  (pr : Prover V P)

/-- The (unnormalized) global state on `(M, W) ⊗ P` just before the verifier's circuit `j`
(`j = 0, …, ℓ`): `|0̄⟩_{MW} ⊗ |χ⟩` for `j = 0`, then `P_j V_j ⋯ P_1 V_1 (|0̄⟩ ⊗ |χ⟩)`. -/
noncomputable def stateBefore : ℕ → (V.Wire × P → ℂ)
  | 0 => fun a => if a.1 = (fun _ => false) then pr.init a.2 else 0
  | j + 1 =>
    if h : j < V.rounds then
      V.liftP (pr.action ⟨j, h⟩) *ᵥ
        (V.liftV P (circuitMatrix (V.circuits ⟨j, by omega⟩)) *ᵥ stateBefore j)
    else stateBefore j

/-- The state just before the verifier's final circuit `V_{ℓ+1}` (after the prover's last action). -/
noncomputable def preFinalState : V.Wire × P → ℂ := pr.stateBefore V.rounds

/-- The terminal state on `(M, W) ⊗ P` before the final measurement: `V_{ℓ+1} P_ℓ ⋯ P_1 V_1`
applied to `|0̄⟩ ⊗ |χ⟩`. -/
noncomputable def terminalState : V.Wire × P → ℂ :=
  V.liftV P (circuitMatrix (V.circuits (Fin.last V.rounds))) *ᵥ pr.preFinalState

/-- The probability that `V` accepts when interacting with this prover: the squared norm of the
component of the terminal state with output wire `1`. -/
noncomputable def acceptProb : ℝ :=
  ∑ a : V.Wire × P, if a.1 V.output then ‖pr.terminalState a‖ ^ 2 else 0

end Prover

namespace IPVerifier

variable {G : GateSet} (V : IPVerifier G)

/-- Completeness `c` on this input: some prover is accepted with probability at least `c`. -/
def AcceptsWith (c : ℝ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (pr : Prover V P), c ≤ pr.acceptProb

/-- Some prover is accepted with probability exactly `p`. -/
def AcceptsExactly (p : ℝ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (pr : Prover V P), pr.acceptProb = p

/-- Soundness `s` on this input: every prover is accepted with probability at most `s`. -/
def AcceptsAllAtMost (s : ℝ) : Prop :=
  ∀ (P : Type) [Fintype P] [DecidableEq P] (pr : Prover V P), pr.acceptProb ≤ s

end IPVerifier

/-- A preparation circuit for a pure state on an `n`-qubit register: a circuit over `G` on `n`
qubits and `ancillas` ancillary qubits, all started in `|0⟩`. -/
structure PrepCircuit (G : GateSet) (n : ℕ) where
  /-- The number of ancillary qubits. -/
  ancillas : ℕ
  /-- The circuit. -/
  gates : List (Instr G (n + ancillas))

namespace PrepCircuit

variable {G : GateSet} {n : ℕ} (C : PrepCircuit G n)

/-- The prepared vector `(I ⊗ ⟨0̄|_anc) C |0̄⟩` on the `n`-qubit register. -/
noncomputable def prepared : Basis n → ℂ := fun w =>
  circuitMatrix C.gates (Fin.append w fun _ => false) (fun _ => false)

/-- Self-delimiting binary code: the ancilla count in unary, then the circuit. -/
def encode : Str := encNat C.ancillas ++ encodeGates C.gates

end PrepCircuit

/-- The vector prepared by `C` on `V`'s register `(M, W)` is a state (a unit vector, so the ancillas
end in `|0̄⟩`) that `V`'s final measurement accepts with certainty: it has no component with output
wire `0`. -/
def IPVerifier.PrepAcceptedWithCertainty {G : GateSet} (V : IPVerifier G)
    (C : PrepCircuit G (V.msgQubits + V.privQubits)) : Prop :=
  (∑ w, ‖C.prepared w‖ ^ 2 = 1) ∧ ∀ w : V.Wire, w V.output = false → C.prepared w = 0

/-- The vector `|Φ⁺⟩_{z z'} ⊗ |0̄⟩` on an `n`-qubit register: an EPR pair `(|00⟩ + |11⟩)/√2` on the
wires `z ≠ z'` and `|0⟩` on every other wire. -/
noncomputable def eprVec {n : ℕ} (z z' : Fin n) : Basis n → ℂ := fun u =>
  if (∀ i, i ≠ z → i ≠ z' → u i = false) ∧ u z = u z' then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

/-- `QIP(2)[c, s]` over the gate set `G`: two-message quantum interactive proofs (`ℓ = 1`: the
verifier's circuit `V₁` prepares `(M, W)` from `|0̄⟩` and sends `M`; the prover returns `M`; the
verifier applies `V₂` and measures). A polynomial-time multi-stack machine maps every input `x` to the
code of a verifier `V_x` with `ℓ = 1` such that every yes input has a prover accepted with probability
at least `c` and on every no input every prover is accepted with probability at most `s`. Numbers in the
code are in unary, so register sizes and circuit sizes are polynomial in `|x|`. -/
def QIP2 (G : GateSet) (c s : ℝ) : Set PromiseProblem :=
  {L | ∃ (gen : Str → Str) (V : Str → IPVerifier G),
    PolyTimeComputable gen ∧ (∀ x, gen x = (V x).encode) ∧ (∀ x, (V x).rounds = 1) ∧
    (∀ x ∈ L.yes, (V x).AcceptsWith c) ∧ (∀ x ∈ L.no, (V x).AcceptsAllAtMost s)}

end PerfCompQPS


