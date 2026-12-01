-- Prove2me | Definitions.hex_51.hex_47.Def_QFairEx_StorageModel
-- name    : QFairEx_StorageModel
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T19:12:49.915442+00:00
-- url     : https://prove2.me/theorems/51470f3b-e9de-5433-a4a7-afcaf0e70db5
-- title:
--   Fair exchange with a trusted party with quantum storage: protocols, adversaries, real and honest executions (§5.2, §6.1)
-- statement:
--   **The model of Sections 5.2 and 6.1.** Two exchange parties $P_0,P_1$ and a trusted party $T$ communicate in synchronous rounds over private authenticated channels. In Section 6.1 the trusted party is "a classical trusted party with quantum storage, denoted CTQS, that performs classical computation and has access to quantum memory, but performs no quantum computation. It may receive quantum registers from either exchange party, retain them, and send selected registers to either party in an order of its choosing. … It performs no quantum state preparation, measurement, or other transformation of the stored states."
--
--   All quantum registers consist of wires (qubits): the private wires of $P_0$, the private wires of $P_1$, and the storage wires of the trusted party.
--
--   **A protocol** (`StorageProtocol n0 n1`) for inputs of $n_0$ and $n_1$ qubits consists of:
--   - the numbers of private wires of the parties, with the positions of their input registers (the other private wires start in $|0\dots0\rangle$) and of their output registers on `acc` and on `rej`;
--   - the storage wires and the **trusted inventory**: the trusted party's initial classical state together with the state of the storage, a cq-state independent of the inputs;
--   - for each round, the trusted party's classical sampling of its new state, a classical message for each party, and for each party an ordered list of storage wires **lent** to it for the round;
--   - the step of each honest party: a cq-instrument on its private wires and the lent slots, from (memory, message) to (memory, reply). A party sees the slots in the order chosen by the trusted party, not which storage wires they are. Slots return at the end of the round. Delivery of a register is a loan that the recipient moves into its private wires;
--   - the trusted party's classical update on the replies, and an operator `ttpOp` that it applies to its storage at the end of a round. `IsCTQS` says that this operator is always the identity — the trusted party of Section 6.1. (The field exists so that the simulator of Section 7, which plays the trusted party and applies gates to registers that it keeps, is an execution of the same kind.)
--
--   One round of this model is a request round followed by a response round of the paper.
--
--   **Adversaries** (`Adversary0`, `Adversary1`): static malicious corruption of one party, rushing. In each round the adversary, having received the message addressed to the corrupted party and its slots, applies an arbitrary cq-instrument to the corrupted party's private wires, the slots and its own register $E$, with classical output the reply. An omitted quantum response is an arbitrary corruption of the returned slots, and an omitted or malformed classical response is a reply that the trusted party replaces by its default ("Missing responses"). Its output register $O_A$ is $E$ after the last round. `IsValid` asks that its actions be instruments.
--
--   **Real execution** (`realState0/1`, `realAcc0`, `realRej0`, `realAcc1`, `realRej1`): from an arbitrary joint operator $\rho_{I_0I_1E}$, the execution with honest $P_h$ and adversary $A$; $\mathrm{REAL}^h_{\Pi,A}(\rho)$ is the joint state of $O_h=(d_h,\sigma_h)$ and $O_A$, given as its two blocks $d_h=\mathrm{acc}$ and $d_h=\mathrm{rej}$, all other registers traced out.
--
--   **Honest execution** (`honestState`, `honestAccAcc`): both parties follow the protocol; the block where both output `acc`, as a joint operator on the two outputs and $E$.
--
--   `StorageProtocol.IsValid` records well-formedness of a protocol (Markov kernels, instruments, disjoint duplicate-free loans, normalized inventory, unitary trusted operations).
-- source:
--   Chung, Lee, Raizes, Thyagarajan, Quantum Fair Exchange, STOC 2027 submission (manuscript of 2026-11-02, sha256 0099b883…), §5.2 pp.30–31 (security setting, communication, real world), §6.1 p.33 (CTQS), "Missing responses" pp.40–41

import Mathlib
import Definitions.hex_7f.hex_54.Def_QFairEx_IsCPInstrument
import Definitions.hex_36.hex_d7.Def_InvariantMoneySecurity_Decomposition_QuantumModel
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

set_option autoImplicit false

noncomputable section

namespace QFairEx

open InvariantMoneySecurity.Decomposition (Bits)
open scoped ComplexOrder

/-!
# Fair exchange with a trusted party with quantum storage: the model

Chung, Lee, Raizes, Thyagarajan, *Quantum Fair Exchange*, STOC 2027 submission (manuscript of
2026-11-02, sha256 0099b883…), §5.2 (pp.30–31: security setting, communication, real world) and
§6.1 (p.33: "a classical trusted party with quantum storage, denoted CTQS, that performs
classical computation and has access to quantum memory, but performs no quantum computation. It
may receive quantum registers from either exchange party, retain them, and send selected
registers to either party in an order of its choosing. … It performs no quantum state
preparation, measurement, or other transformation of the stored states.").

All quantum registers are made of wires (qubits). The wires are split into the private wires of
`P₀` (`p0` of them), the private wires of `P₁` and the storage wires of the trusted party, indexed
by a finite type `W`. The global computational basis is `Bits p0 × Bits p1 × (W → Bool)`.
-/

/-- The global computational basis: private wires of `P₀`, private wires of `P₁`, storage. -/
abbrev Wires (p0 p1 : ℕ) (W : Type) : Type := Bits p0 × Bits p1 × (W → Bool)

/-- The contents of the lent slots `ℓ` in a storage string `z`, in slot order. -/
def readSlots {W : Type} {m : ℕ} (ℓ : Fin m → W) (z : W → Bool) : Bits m := fun i => z (ℓ i)

/-- The storage string `z` with the lent slots `ℓ` overwritten by `u`. -/
def writeSlots {W : Type} [DecidableEq W] {m : ℕ} (ℓ : Fin m → W) (z : W → Bool) (u : Bits m) :
    W → Bool :=
  fun w => match (List.finRange m).find? (fun i => ℓ i = w) with
    | some i => u i
    | none => z w

section Lifts

variable {p0 p1 m : ℕ} {W : Type} [DecidableEq W] {α : Type}

/-- A linear map on the operators of (`P₀`'s private wires × `m` slots), applied to a global
operator: it acts on `P₀`'s private wires and on the storage wires `ℓ 0, …, ℓ (m−1)`, and as the
identity on every other wire and on the passive register `α`. -/
def liftP0 (ℓ : Fin m → W)
    (Φ : Matrix (Bits p0 × Bits m) (Bits p0 × Bits m) ℂ →
      Matrix (Bits p0 × Bits m) (Bits p0 × Bits m) ℂ)
    (X : Matrix (Wires p0 p1 W × α) (Wires p0 p1 W × α) ℂ) :
    Matrix (Wires p0 p1 W × α) (Wires p0 p1 W × α) ℂ :=
  fun g g' =>
    Φ (fun a a' => X ((a.1, g.1.2.1, writeSlots ℓ g.1.2.2 a.2), g.2)
        ((a'.1, g'.1.2.1, writeSlots ℓ g'.1.2.2 a'.2), g'.2))
      (g.1.1, readSlots ℓ g.1.2.2) (g'.1.1, readSlots ℓ g'.1.2.2)

/-- The same for `P₁`. -/
def liftP1 (ℓ : Fin m → W)
    (Φ : Matrix (Bits p1 × Bits m) (Bits p1 × Bits m) ℂ →
      Matrix (Bits p1 × Bits m) (Bits p1 × Bits m) ℂ)
    (X : Matrix (Wires p0 p1 W × α) (Wires p0 p1 W × α) ℂ) :
    Matrix (Wires p0 p1 W × α) (Wires p0 p1 W × α) ℂ :=
  fun g g' =>
    Φ (fun a a' => X ((g.1.1, a.1, writeSlots ℓ g.1.2.2 a.2), g.2)
        ((g'.1.1, a'.1, writeSlots ℓ g'.1.2.2 a'.2), g'.2))
      (g.1.2.1, readSlots ℓ g.1.2.2) (g'.1.2.1, readSlots ℓ g'.1.2.2)

/-- A linear map on the operators of (`P₀`'s private wires × `m` slots × the register `α`),
applied to a global operator: the action of an adversary that controls `P₀` and holds `α`. -/
def liftA0 (ℓ : Fin m → W)
    (Ψ : Matrix ((Bits p0 × Bits m) × α) ((Bits p0 × Bits m) × α) ℂ →
      Matrix ((Bits p0 × Bits m) × α) ((Bits p0 × Bits m) × α) ℂ)
    (X : Matrix (Wires p0 p1 W × α) (Wires p0 p1 W × α) ℂ) :
    Matrix (Wires p0 p1 W × α) (Wires p0 p1 W × α) ℂ :=
  fun g g' =>
    Ψ (fun a a' => X ((a.1.1, g.1.2.1, writeSlots ℓ g.1.2.2 a.1.2), a.2)
        ((a'.1.1, g'.1.2.1, writeSlots ℓ g'.1.2.2 a'.1.2), a'.2))
      ((g.1.1, readSlots ℓ g.1.2.2), g.2) ((g'.1.1, readSlots ℓ g'.1.2.2), g'.2)

/-- The action of an adversary that controls `P₁` and holds `α`. -/
def liftA1 (ℓ : Fin m → W)
    (Ψ : Matrix ((Bits p1 × Bits m) × α) ((Bits p1 × Bits m) × α) ℂ →
      Matrix ((Bits p1 × Bits m) × α) ((Bits p1 × Bits m) × α) ℂ)
    (X : Matrix (Wires p0 p1 W × α) (Wires p0 p1 W × α) ℂ) :
    Matrix (Wires p0 p1 W × α) (Wires p0 p1 W × α) ℂ :=
  fun g g' =>
    Ψ (fun a a' => X ((g.1.1, a.1.1, writeSlots ℓ g.1.2.2 a.1.2), a.2)
        ((g'.1.1, a'.1.1, writeSlots ℓ g'.1.2.2 a'.1.2), a'.2))
      ((g.1.2.1, readSlots ℓ g.1.2.2), g.2) ((g'.1.2.1, readSlots ℓ g'.1.2.2), g'.2)

/-- The trusted party's operation `Θ` on its storage, applied to a global operator:
`X ↦ (1 ⊗ Θ ⊗ 1) X (1 ⊗ Θ ⊗ 1)†`. -/
def liftT [Fintype W] (Θ : Matrix (W → Bool) (W → Bool) ℂ)
    (X : Matrix (Wires p0 p1 W × α) (Wires p0 p1 W × α) ℂ) :
    Matrix (Wires p0 p1 W × α) (Wires p0 p1 W × α) ℂ :=
  fun g g' => ∑ z : W → Bool, ∑ z' : W → Bool,
    Θ g.1.2.2 z * X ((g.1.1, g.1.2.1, z), g.2) ((g'.1.1, g'.1.2.1, z'), g'.2) * star (Θ g'.1.2.2 z')

end Lifts

/-- The state of the wires `f 0, …, f (k−1)` of a `p`-wire register together with a second
register `α`: all other wires are traced out. -/
def pickWires {p k : ℕ} {α : Type} (f : Fin k → Fin p)
    (X : Matrix (Bits p × α) (Bits p × α) ℂ) : Matrix (Bits k × α) (Bits k × α) ℂ :=
  fun u u' => ∑ x : Bits p, ∑ x' : Bits p,
    if (x ∘ f = u.1 ∧ x' ∘ f = u'.1 ∧ ∀ w, w ∉ Set.range f → x w = x' w)
      then X (x, u.2) (x', u'.2) else 0

/-- **A fair-exchange protocol with a trusted party with quantum storage** (§6.1), for input
registers of `n0` and `n1` qubits.

* `p0`, `p1`: the numbers of private wires of `P₀` and `P₁`. The wires `inWire_b` of `P_b` hold
  its input register `I_b`; the others are its workspace, initially `|0…0⟩`.
* `W`: the storage wires of the trusted party.
* `inventory`: the trusted party's initial classical state together with the state of its
  storage, a cq-state `c ↦ ω_c` (§6.1: "before the protocol starts, CTQS already holds the
  following prescribed logical inventory, trustedly prepared"). It does not depend on the inputs.
* `ttpSend r`: at the start of round `r` the trusted party, from its classical state, samples its
  new state, a classical message for each party, and for each party an ordered list of storage
  wires that it lends to that party for the round.
* `step0 r m`, `step1 r m`: the step of an honest party in round `r` when it is lent `m` slots: a
  cq-instrument on its private wires and the `m` slots, with classical input its memory and the
  message received, and classical output its new memory and its reply. The slots return to the
  trusted party at the end of the round. A party sees the slots in the order chosen by the
  trusted party; it does not see which storage wires they are.
* `ttpRecv r`: the trusted party's update on the two replies.
* `dec_b`: the decision of `P_b` after the last round (`true` is `acc`); `outAcc_b`, `outRej_b`:
  the private wires that hold its quantum output on `acc` (`n_{1−b}` qubits) and on `rej`
  (`n_b` qubits).
* `ttpOp r c`: an operator that the trusted party applies to its storage at the end of round
  `r`, when its classical state after processing the replies is `c`. For the trusted party of §6.1 ("CTQS … performs no quantum
  state preparation, measurement, or other transformation of the stored states") it is the
  identity; this is the predicate `IsCTQS`. The field is there so that the simulator of §7, which
  plays the trusted party and does apply gates to registers that it keeps, is an execution of the
  same kind.

One round of this model (the trusted party sends, the parties reply, the trusted party processes
the replies) is a request round followed by a response round of the paper ("A response to a
request is due by the end of the round following the request"). -/
structure StorageProtocol (n0 n1 : ℕ) where
  p0 : ℕ
  p1 : ℕ
  /-- The storage wires. -/
  W : Type
  [fintypeW : Fintype W]
  [decEqW : DecidableEq W]
  /-- The trusted party's classical state. -/
  C : Type
  /-- The classical memories of the parties. -/
  K0 : Type
  K1 : Type
  /-- Classical messages from the trusted party. -/
  Msg0 : Type
  Msg1 : Type
  /-- Classical replies to the trusted party. -/
  Rep0 : Type
  Rep1 : Type
  /-- The number of rounds. -/
  rounds : ℕ
  inventory : C → Matrix (W → Bool) (W → Bool) ℂ
  init0 : K0
  init1 : K1
  ttpOp : ℕ → C → Matrix (W → Bool) (W → Bool) ℂ
  ttpSend : ℕ → C → C × (Msg0 × Msg1) × (List W × List W) → ℝ
  step0 : ℕ → (m : ℕ) → K0 × Msg0 → K0 × Rep0 →
    Matrix (Bits p0 × Bits m) (Bits p0 × Bits m) ℂ → Matrix (Bits p0 × Bits m) (Bits p0 × Bits m) ℂ
  step1 : ℕ → (m : ℕ) → K1 × Msg1 → K1 × Rep1 →
    Matrix (Bits p1 × Bits m) (Bits p1 × Bits m) ℂ → Matrix (Bits p1 × Bits m) (Bits p1 × Bits m) ℂ
  ttpRecv : ℕ → C × (Rep0 × Rep1) → C → ℝ
  dec0 : K0 → Bool
  dec1 : K1 → Bool
  outAcc0 : Fin n1 → Fin p0
  outRej0 : Fin n0 → Fin p0
  outAcc1 : Fin n0 → Fin p1
  outRej1 : Fin n1 → Fin p1
  inWire0 : Fin n0 → Fin p0
  inWire1 : Fin n1 → Fin p1

attribute [instance] StorageProtocol.fintypeW StorageProtocol.decEqW

namespace StorageProtocol

variable {n0 n1 : ℕ} (P : StorageProtocol n0 n1)

/-- **The trusted party is a classical trusted party with quantum storage** (CTQS, §6.1): it
applies no operation to the stored states. -/
def IsCTQS : Prop := ∀ r c, P.ttpOp r c = 1

/-- The protocol is well formed: the trusted party's samplings are Markov kernels; the lists of
lent wires have no repetition and are disjoint from one another; the honest steps are
cq-instruments; the inventory is a cq-state of total trace one; the trusted operations are
unitary. -/
structure IsValid : Prop where
  send : ∀ r, IsMarkovKernel (P.ttpSend r)
  recv : ∀ r, IsMarkovKernel (P.ttpRecv r)
  slots : ∀ r c out, P.ttpSend r c out ≠ 0 → (out.2.2.1 ++ out.2.2.2).Nodup
  step0 : ∀ r m, IsCPInstrument (P.step0 r m)
  step1 : ∀ r m, IsCPInstrument (P.step1 r m)
  inventory_psd : ∀ c, (P.inventory c).PosSemidef
  inventory_trace : HasSum (fun c => (P.inventory c).trace) 1
  op_unitary : ∀ r c, (P.ttpOp r c).conjTranspose * P.ttpOp r c = 1

/-- **An adversary controlling `P₁`** (§5.2: static malicious corruption, rushing): in round `r`,
having received the message addressed to `P₁` and `m` slots, it applies an arbitrary
cq-instrument to `P₁`'s private wires, the slots and its own register `ε`, with classical output
the reply sent to the trusted party.

An omitted quantum response is an arbitrary corruption of the slots (they always return), and an
omitted or malformed classical response is a reply that the trusted party replaces by its
default ("Missing responses", pp.40–41). The adversary's output register `O_A` is `ε` after the
last round; its action in the last round is its "final quantum operation". -/
structure Adversary1 (ε : Type) where
  act : ℕ → (m : ℕ) → P.Msg1 → P.Rep1 →
    Matrix ((Bits P.p1 × Bits m) × ε) ((Bits P.p1 × Bits m) × ε) ℂ →
    Matrix ((Bits P.p1 × Bits m) × ε) ((Bits P.p1 × Bits m) × ε) ℂ

/-- An adversary controlling `P₀`. -/
structure Adversary0 (ε : Type) where
  act : ℕ → (m : ℕ) → P.Msg0 → P.Rep0 →
    Matrix ((Bits P.p0 × Bits m) × ε) ((Bits P.p0 × Bits m) × ε) ℂ →
    Matrix ((Bits P.p0 × Bits m) × ε) ((Bits P.p0 × Bits m) × ε) ℂ

/-- The adversary's actions are quantum operations: for every round, number of slots and message,
its action is an instrument indexed by the reply. -/
def Adversary1.IsValid {P : StorageProtocol n0 n1} {ε : Type} [Fintype ε] (A : P.Adversary1 ε) :
    Prop :=
  ∀ r m, IsCPInstrument (fun (msg : P.Msg1) (rep : P.Rep1) => A.act r m msg rep)

def Adversary0.IsValid {P : StorageProtocol n0 n1} {ε : Type} [Fintype ε] (A : P.Adversary0 ε) :
    Prop :=
  ∀ r m, IsCPInstrument (fun (msg : P.Msg0) (rep : P.Rep0) => A.act r m msg rep)

/-- The initial global operator for a joint input operator `ρ` on `I₀ I₁ E`: the input registers
on the input wires, `|0…0⟩` on the workspaces, and the inventory `ω` on the storage. -/
def initOp {ε : Type} (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ)
    (ω : Matrix (P.W → Bool) (P.W → Bool) ℂ) :
    Matrix (Wires P.p0 P.p1 P.W × ε) (Wires P.p0 P.p1 P.W × ε) ℂ :=
  fun g g' =>
    if (∀ w, w ∉ Set.range P.inWire0 → g.1.1 w = false ∧ g'.1.1 w = false) ∧
       (∀ w, w ∉ Set.range P.inWire1 → g.1.2.1 w = false ∧ g'.1.2.1 w = false)
    then ρ (g.1.1 ∘ P.inWire0, g.1.2.1 ∘ P.inWire1, g.2)
        (g'.1.1 ∘ P.inWire0, g'.1.2.1 ∘ P.inWire1, g'.2) * ω g.1.2.2 g'.1.2.2
    else 0

/-! ### Real execution with an honest `P₀` (the adversary controls `P₁`) -/

/-- The joint cq-state during a real execution with honest `P₀`: for each classical state of the
trusted party and of `P₀`, an operator on all wires and the adversary's register. -/
abbrev RState0 (ε : Type) : Type :=
  P.C × P.K0 → Matrix (Wires P.p0 P.p1 P.W × ε) (Wires P.p0 P.p1 P.W × ε) ℂ

/-- One round of the real execution with honest `P₀`: the trusted party sends, `P₀` and the
adversary act on their wires and slots (the adversary after seeing its message), the slots
return, and the trusted party processes the replies (and then applies its operation to the
storage, the identity for a CTQS). -/
def realRound0 {ε : Type} (A : P.Adversary1 ε) (r : ℕ) (σ : P.RState0 ε) : P.RState0 ε :=
  fun y => liftT (P.ttpOp r y.1) (∑' (c : P.C) (k : P.K0) (c' : P.C) (msg : P.Msg0 × P.Msg1)
      (sl : List P.W × List P.W) (rep : P.Rep0 × P.Rep1),
    ((P.ttpSend r c (c', msg, sl) * P.ttpRecv r (c', rep) y.1 : ℝ) : ℂ) •
      liftA1 sl.2.get (A.act r sl.2.length msg.2 rep.2)
        (liftP0 sl.1.get (P.step0 r sl.1.length (k, msg.1) (y.2, rep.1)) (σ (c, k))))

/-- The real execution with honest `P₀` after `r` rounds. -/
def realState0 {ε : Type} (A : P.Adversary1 ε)
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) : ℕ → P.RState0 ε
  | 0 => fun y => open Classical in if y.2 = P.init0 then P.initOp ρ (P.inventory y.1) else 0
  | r + 1 => P.realRound0 A (r + 1) (realState0 A ρ r)

/-- The operator of `P₀`'s private wires and the adversary's register, all other wires traced
out. -/
def reduce0 {ε : Type} (X : Matrix (Wires P.p0 P.p1 P.W × ε) (Wires P.p0 P.p1 P.W × ε) ℂ) :
    Matrix (Bits P.p0 × ε) (Bits P.p0 × ε) ℂ :=
  fun u u' => ∑ x : Bits P.p1, ∑ z : P.W → Bool, X ((u.1, x, z), u.2) ((u'.1, x, z), u'.2)

/-- `REAL⁰` on the branch `d₀ = acc`: the subnormalized joint state of `P₀`'s quantum output
(`n1` qubits) and the adversary's register after the last round. -/
def realAcc0 {ε : Type} (A : P.Adversary1 ε)
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) :
    Matrix (Bits n1 × ε) (Bits n1 × ε) ℂ :=
  ∑' y : P.C × P.K0, if P.dec0 y.2 = true
    then pickWires P.outAcc0 (P.reduce0 (P.realState0 A ρ P.rounds y)) else 0

/-- `REAL⁰` on the branch `d₀ = rej` (`n0` output qubits). -/
def realRej0 {ε : Type} (A : P.Adversary1 ε)
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) :
    Matrix (Bits n0 × ε) (Bits n0 × ε) ℂ :=
  ∑' y : P.C × P.K0, if P.dec0 y.2 = false
    then pickWires P.outRej0 (P.reduce0 (P.realState0 A ρ P.rounds y)) else 0

/-! ### Real execution with an honest `P₁` (the adversary controls `P₀`) -/

/-- The joint cq-state during a real execution with honest `P₁`. -/
abbrev RState1 (ε : Type) : Type :=
  P.C × P.K1 → Matrix (Wires P.p0 P.p1 P.W × ε) (Wires P.p0 P.p1 P.W × ε) ℂ

/-- One round of the real execution with honest `P₁`. -/
def realRound1 {ε : Type} (A : P.Adversary0 ε) (r : ℕ) (σ : P.RState1 ε) : P.RState1 ε :=
  fun y => liftT (P.ttpOp r y.1) (∑' (c : P.C) (k : P.K1) (c' : P.C) (msg : P.Msg0 × P.Msg1)
      (sl : List P.W × List P.W) (rep : P.Rep0 × P.Rep1),
    ((P.ttpSend r c (c', msg, sl) * P.ttpRecv r (c', rep) y.1 : ℝ) : ℂ) •
      liftA0 sl.1.get (A.act r sl.1.length msg.1 rep.1)
        (liftP1 sl.2.get (P.step1 r sl.2.length (k, msg.2) (y.2, rep.2)) (σ (c, k))))

/-- The real execution with honest `P₁` after `r` rounds. -/
def realState1 {ε : Type} (A : P.Adversary0 ε)
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) : ℕ → P.RState1 ε
  | 0 => fun y => open Classical in if y.2 = P.init1 then P.initOp ρ (P.inventory y.1) else 0
  | r + 1 => P.realRound1 A (r + 1) (realState1 A ρ r)

/-- The operator of `P₁`'s private wires and the adversary's register. -/
def reduce1 {ε : Type} (X : Matrix (Wires P.p0 P.p1 P.W × ε) (Wires P.p0 P.p1 P.W × ε) ℂ) :
    Matrix (Bits P.p1 × ε) (Bits P.p1 × ε) ℂ :=
  fun u u' => ∑ x : Bits P.p0, ∑ z : P.W → Bool, X ((x, u.1, z), u.2) ((x, u'.1, z), u'.2)

/-- `REAL¹` on the branch `d₁ = acc` (`n0` output qubits). -/
def realAcc1 {ε : Type} (A : P.Adversary0 ε)
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) :
    Matrix (Bits n0 × ε) (Bits n0 × ε) ℂ :=
  ∑' y : P.C × P.K1, if P.dec1 y.2 = true
    then pickWires P.outAcc1 (P.reduce1 (P.realState1 A ρ P.rounds y)) else 0

/-- `REAL¹` on the branch `d₁ = rej` (`n1` output qubits). -/
def realRej1 {ε : Type} (A : P.Adversary0 ε)
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) :
    Matrix (Bits n1 × ε) (Bits n1 × ε) ℂ :=
  ∑' y : P.C × P.K1, if P.dec1 y.2 = false
    then pickWires P.outRej1 (P.reduce1 (P.realState1 A ρ P.rounds y)) else 0

/-! ### Honest execution (both parties follow the protocol) -/

/-- The joint cq-state during an honest execution: for each classical state of the trusted party
and of the two parties, an operator on all wires and a reference register `ε` (the register `E`
of the initial joint state, on which nobody acts). -/
abbrev HState (ε : Type) : Type :=
  P.C × P.K0 × P.K1 → Matrix (Wires P.p0 P.p1 P.W × ε) (Wires P.p0 P.p1 P.W × ε) ℂ

/-- One round of the honest execution. -/
def honestRound {ε : Type} (r : ℕ) (σ : P.HState ε) : P.HState ε :=
  fun y => liftT (P.ttpOp r y.1) (∑' (c : P.C) (k0 : P.K0) (k1 : P.K1) (c' : P.C)
      (msg : P.Msg0 × P.Msg1) (sl : List P.W × List P.W) (rep : P.Rep0 × P.Rep1),
    ((P.ttpSend r c (c', msg, sl) * P.ttpRecv r (c', rep) y.1 : ℝ) : ℂ) •
      liftP1 sl.2.get (P.step1 r sl.2.length (k1, msg.2) (y.2.2, rep.2))
        (liftP0 sl.1.get (P.step0 r sl.1.length (k0, msg.1) (y.2.1, rep.1)) (σ (c, k0, k1))))

/-- The honest execution after `r` rounds. -/
def honestState {ε : Type}
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) : ℕ → P.HState ε
  | 0 => fun y => open Classical in
      if y.2.1 = P.init0 ∧ y.2.2 = P.init1 then P.initOp ρ (P.inventory y.1) else 0
  | r + 1 => P.honestRound (r + 1) (honestState ρ r)

/-- The operator of the `acc`-output wires of `P₀` (`n1` qubits), the `acc`-output wires of `P₁`
(`n0` qubits) and the reference register, all other wires traced out. -/
def bothOut {ε : Type} (X : Matrix (Wires P.p0 P.p1 P.W × ε) (Wires P.p0 P.p1 P.W × ε) ℂ) :
    Matrix (Bits n1 × Bits n0 × ε) (Bits n1 × Bits n0 × ε) ℂ :=
  fun u u' => ∑ a0 : Bits P.p0, ∑ a0' : Bits P.p0, ∑ a1 : Bits P.p1, ∑ a1' : Bits P.p1,
    ∑ z : P.W → Bool,
      if a0 ∘ P.outAcc0 = u.1 ∧ a0' ∘ P.outAcc0 = u'.1 ∧
          a1 ∘ P.outAcc1 = u.2.1 ∧ a1' ∘ P.outAcc1 = u'.2.1 ∧
          (∀ w, w ∉ Set.range P.outAcc0 → a0 w = a0' w) ∧
          (∀ w, w ∉ Set.range P.outAcc1 → a1 w = a1' w)
        then X ((a0, a1, z), u.2.2) ((a0', a1', z), u'.2.2) else 0

/-- The honest execution on the branch where both parties output `acc`: the subnormalized joint
state of the output of `P₀`, the output of `P₁` and the reference register. -/
def honestAccAcc {ε : Type}
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) :
    Matrix (Bits n1 × Bits n0 × ε) (Bits n1 × Bits n0 × ε) ℂ :=
  ∑' y : P.C × P.K0 × P.K1, if P.dec0 y.2.1 = true ∧ P.dec1 y.2.2 = true
    then P.bothOut (P.honestState ρ P.rounds y) else 0

end StorageProtocol

end QFairEx


