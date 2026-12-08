-- Prove2me | Definitions.hex_95.hex_5e.Def_ModularQMA_Interaction
-- name    : ModularQMA_Interaction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:47.585594+00:00
-- url     : https://prove2.me/theorems/955e8c0a-0c3e-5885-9365-c33f0fa4d7ab
-- title:
--   Interactive protocols between QPT provers and (P)PT verifiers: verifier programs, provers, executions, communication, running time, normal form of §5.4
-- statement:
--   Interactions $z\leftarrow\langle P(1^\lambda,\cdot),V(1^\lambda,\cdot)\rangle$. A verifier is a program (`VProg`): uniform coins, uniform samples from $\{0,\dots,k\}$, classical messages and (for the verifier of §5.2, which sends claw states) quantum messages, each followed by the prover's reply of a declared length, measured in the computational basis; sequential composition is `bind`. A prover is a `Server`: a message register, a private register with an arbitrary initial state (advice and inputs), and one circuit per move; a QPT prover family has polynomial size. An execution gives the final classical-quantum state (verifier output, prover's next move, prover's register). Communication complexity counts the bits exchanged (p. 17); total variation distance and distinguishers on outputs are defined on these states. A canonical verifier (`CVer`, §5.4: seed, then deterministic) is run by one multi-stack machine, and its running time is the sum of the machine's times over the run plus the sizes of the circuits preparing quantum messages; PPT means completely classical and polynomial time. Boolean circuits (NAND) give the description size $|f|$. A normal-form verifier (§5.4) has seed $s$, prover messages $m_1,\dots,m_r$, messages $f_i(s,m_1,\dots,m_i)$ and output $f_r(s,m_1,\dots,m_r)\in Z\cup\{\bot\}$.
--
--   **Formalization Note** The prover's whole message register is measured after each move; a prover keeps what it needs in its private register. A message longer than the prover's message register is truncated (a quantum one partially traced), which only weakens that prover.
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, §3.2–§3.5, pp. 9–13; §5.4, p. 33

import Mathlib
import Definitions.hex_2a.hex_27.Def_ModularQMA_Basics

set_option autoImplicit false

/-!
# Interactive protocols between a QPT prover and a (P)PT verifier

Bartusek–Liu–Malavolta, arXiv:2606.10408v1, §3.2–§3.5 (pp. 9–13), §5.4 (p. 33): interactions
`z ← ⟨P(1^λ, ·), V(1^λ, ·)⟩` between a QPT prover (receiver, server) and a verifier (sender,
client), the verifier's output, the communication complexity (number of bits exchanged, p. 17),
the verifier's running time, and the normal form of §5.4.

**Semantics.** A verifier is a program `VProg α` built from coin flips, classical messages and
(for the verifier of §5.2, which sends claw states) quantum messages; after each message it
receives the prover's reply, measured in the computational basis, and it ends with an output in
`α`. Sequential composition of sub-protocols is `VProg.bind`. A prover is a `Server`: a message
register of `nM` qubits, `nP` private qubits with an arbitrary initial state (advice and input),
and one circuit per move on message register and private register. `VProg.run` gives the final
classical-quantum state: a list of branches (verifier output, index of the server's next move,
subnormalized state of the server's private register).

**Efficiency.** A verifier is implemented by a canonical verifier `CVer` (a seed, then one
message per round computed from the seed and the replies so far, and an output) whose classical
computations are performed by one multi-stack machine; its running time is the sum of the
machine's times over the run, plus the size of the circuits preparing its quantum messages.
-/

noncomputable section

namespace ModularQMA

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat PolyTimeComputable)

/-! ### Verifier programs -/

/-- A verifier program with output in `α`: `ret a` outputs `a`; `coin k f` samples a uniform
`s ∈ {0,1}^k`; `send m ℓ f` sends the classical message `m` and receives the prover's reply of
`ℓ` bits; `sendQ k ρ ℓ f` sends the `k`-qubit state `ρ` and receives a classical reply of `ℓ`
bits; `samp k f` samples a uniform `i ∈ {0, …, k}` (local randomness, e.g. one of three tests). -/
inductive VProg (α : Type) : Type
  | ret : α → VProg α
  | coin : (k : ℕ) → (Basis k → VProg α) → VProg α
  | samp : (k : ℕ) → (Fin (k + 1) → VProg α) → VProg α
  | send : Str → ℕ → (Str → VProg α) → VProg α
  | sendQ : (k : ℕ) → Matrix (Basis k) (Basis k) ℂ → ℕ → (Str → VProg α) → VProg α

namespace VProg

/-- Sequential composition. -/
def bind {α β : Type} : VProg α → (α → VProg β) → VProg β
  | ret a, g => g a
  | coin k f, g => coin k fun s => (f s).bind g
  | samp k f, g => samp k fun i => (f i).bind g
  | send m l f, g => send m l fun r => (f r).bind g
  | sendQ k ρ l f, g => sendQ k ρ l fun r => (f r).bind g

/-- Post-processing of the output. -/
def map {α β : Type} (h : α → β) (p : VProg α) : VProg β := p.bind fun a => ret (h a)

/-- The program never sends a quantum message (a completely classical verifier). -/
def IsClassical {α : Type} : VProg α → Prop
  | ret _ => True
  | coin _ f => ∀ s, (f s).IsClassical
  | samp _ f => ∀ i, (f i).IsClassical
  | send _ _ f => ∀ r, (f r).IsClassical
  | sendQ _ _ _ _ => False

/-- Communication complexity at most `c` bits on every branch: each message and each reply
counts its length (a quantum message counts its qubits). -/
def CommWithin {α : Type} : VProg α → ℕ → Prop
  | ret _, _ => True
  | coin _ f, c => ∀ s, (f s).CommWithin c
  | samp _ f, c => ∀ i, (f i).CommWithin c
  | send m l f, c => m.length + l ≤ c ∧ ∀ r, (f r).CommWithin (c - (m.length + l))
  | sendQ k _ l f, c => k + l ≤ c ∧ ∀ r, (f r).CommWithin (c - (k + l))

/-- At most `n` messages (rounds) on every branch. -/
def RoundsWithin {α : Type} : VProg α → ℕ → Prop
  | ret _, _ => True
  | coin _ f, n => ∀ s, (f s).RoundsWithin n
  | samp _ f, n => ∀ i, (f i).RoundsWithin n
  | send _ _ f, n => 1 ≤ n ∧ ∀ r, (f r).RoundsWithin (n - 1)
  | sendQ _ _ _ f, n => 1 ≤ n ∧ ∀ r, (f r).RoundsWithin (n - 1)

end VProg

/-! ### Provers (servers) -/

/-- A prover (server, receiver): a message register of `nM` qubits (wires `0 … nM-1` of its
circuits), `nP` private qubits with an arbitrary initial state (its advice, its quantum input and
its workspace), and one circuit for each of its `moves` moves. -/
structure Server where
  /-- Message register size. -/
  nM : ℕ
  /-- Private qubits. -/
  nP : ℕ
  /-- Initial state of the private register. -/
  init : Matrix (Basis nP) (Basis nP) ℂ
  /-- Number of moves. -/
  moves : ℕ
  /-- The circuit of each move. -/
  circ : Fin moves → Circ (nM + nP)

namespace Server

/-- The unitary of move `j` (the identity after the last move). -/
def unitary (S : Server) (j : ℕ) : Matrix (Basis (S.nM + S.nP)) (Basis (S.nM + S.nP)) ℂ :=
  if h : j < S.moves then circuitMatrix (S.circ ⟨j, h⟩) else 1

/-- Size: qubits plus gates. -/
def size (S : Server) : ℕ := S.nM + S.nP + circSize S.circ

/-- The same server with `r` reference qubits after its private qubits, which it never
touches, and initial state `ρ` on private and reference qubits (`ρ_{A,E}` of §3.4, §3.5). -/
def withRef (S : Server) (r : ℕ) (ρ : Matrix (Basis (S.nP + r)) (Basis (S.nP + r)) ℂ) :
    Server where
  nM := S.nM
  nP := S.nP + r
  init := ρ
  moves := S.moves
  circ j := (S.circ j).map (Instr.mapWires
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩)

end Server

/-- A non-uniform QPT prover family: a density-matrix initial state and polynomial size in `λ`. -/
def IsQPTServer (S : ℕ → Server) : Prop :=
  (∀ lam, IsDensity (S lam).init) ∧ PolyBound fun lam => (S lam).size

/-- Polynomially many qubits, `r(λ) ≤ poly(λ)`, for advice states `ρ_{A,E}`. -/
def PolyQubits (r : ℕ → ℕ) : Prop := PolyBound r

/-! ### Execution -/

/-- All basis states of `k` qubits, as a list. -/
def allBasis (k : ℕ) : List (Basis k) := (Finset.univ : Finset (Basis k)).toList

/-- A `k`-qubit state placed in an `n`-qubit register: padded with `|0⟩` if `k ≤ n`, its first
`n` qubits (the rest traced out) if `k > n`. -/
def fitDM {k : ℕ} (n : ℕ) (ρ : Matrix (Basis k) (Basis k) ℂ) : Matrix (Basis n) (Basis n) ℂ :=
  let pad : Basis k → Basis n := fun u i => if h : i.val < k then u ⟨i.val, h⟩ else false
  Matrix.of fun y z => ∑ u : Basis k, ∑ v : Basis k,
    if pad u = y ∧ pad v = z ∧ (∀ i : Fin k, n ≤ i.val → u i = v i) then ρ u v else 0

/-- A branch of an execution: the verifier's output, the index of the prover's next move, and the
subnormalized state of the prover's private register. -/
abbrev Branch (α : Type) (n : ℕ) := α × ℕ × Matrix (Basis n) (Basis n) ℂ

/-- Execution of a verifier program against the prover `S` from move `j` with private state `σ`:
the verifier's message is put in the message register, the prover applies its circuit of move
`j`, and the message register is measured in the computational basis; its first `ℓ` bits are
the reply. Coins are averaged. -/
def VProg.run (S : Server) {α : Type} :
    VProg α → ℕ → Matrix (Basis S.nP) (Basis S.nP) ℂ → List (Branch α S.nP)
  | .ret a, j, σ => [(a, j, σ)]
  | .coin k f, j, σ =>
      (allBasis k).flatMap fun s => (f s).run S j (((2 : ℂ) ^ k)⁻¹ • σ)
  | .samp k f, j, σ =>
      (List.finRange (k + 1)).flatMap fun i => (f i).run S j (((k : ℂ) + 1)⁻¹ • σ)
  | .send m l f, j, σ =>
      let ρ := conjM (S.unitary j) (tensorDM (basisDM (ofBits S.nM m)) σ)
      (allBasis S.nM).flatMap fun a => (f ((toBits a).take l)).run S (j + 1) (projFst a ρ)
  | .sendQ _ ρq l f, j, σ =>
      let ρ := conjM (S.unitary j) (tensorDM (fitDM S.nM ρq) σ)
      (allBasis S.nM).flatMap fun a => (f ((toBits a).take l)).run S (j + 1) (projFst a ρ)

/-- The execution of `p` against `S` from its initial state. -/
def exec {α : Type} (p : VProg α) (S : Server) : List (Branch α S.nP) := p.run S 0 S.init

/-- Weight of the branches whose output satisfies `P`. -/
def probOf {α : Type} {n : ℕ} (l : List (Branch α n)) (P : α → Bool) : ℝ :=
  (l.map fun b => if P b.1 then (b.2.2.trace).re else 0).sum

/-- The (subnormalized) state of the prover's register, summed over all branches. -/
def stateOf {α : Type} {n : ℕ} (l : List (Branch α n)) : Matrix (Basis n) (Basis n) ℂ :=
  (l.map fun b => b.2.2).sum

/-- Probability that a distinguisher outputs `1` on (the verifier's output, encoded by `enc`,
and the prover's final register). -/
def accJoint {α : Type} {n : ℕ} (D : QCDist n) (enc : α → Str) (l : List (Branch α n)) : ℝ :=
  (l.map fun b => D.accept (enc b.1) b.2.2).sum

/-- A scalar as a state of zero qubits. -/
def scalarDM (c : ℂ) : Matrix (Basis 0) (Basis 0) ℂ := Matrix.of fun _ _ => c

/-- Probability that a distinguisher outputs `1` on the verifier's output alone. -/
def accOut {α : Type} {n : ℕ} (D : QCDist 0) (enc : α → Str) (l : List (Branch α n)) : ℝ :=
  (l.map fun b => D.accept (enc b.1) (scalarDM b.2.2.trace)).sum

/-- A finitely supported (sub)distribution on strings, as a list of weighted outcomes. -/
abbrev Dist := List (Str × ℝ)

/-- The output distribution of an execution, with outputs encoded by `enc`. -/
def outDist {α : Type} {n : ℕ} (enc : α → Str) (l : List (Branch α n)) : Dist :=
  l.map fun b => (enc b.1, (b.2.2.trace).re)

/-- Weight of an event. -/
def Dist.prob (d : Dist) (E : Str → Bool) : ℝ := (d.map fun p => if E p.1 then p.2 else 0).sum

/-- Total variation distance `TV(d₁, d₂) = sup_E |d₁(E) − d₂(E)|`; the set is nonempty
(`E = ∅`) and bounded by the total weights. -/
def tvDist (d₁ d₂ : Dist) : ℝ :=
  sSup {t | ∃ E : Str → Bool, t = |d₁.prob E - d₂.prob E|}

/-- Probability that a distinguisher with classical input outputs `1` on a distribution. -/
def Dist.accept (D : QCDist 0) (d : Dist) : ℝ :=
  (d.map fun p => p.2 * D.accept p.1 (scalarDM 1)).sum

/-! ### Canonical verifiers and running time -/

/-- A step of a canonical verifier: a classical message `m` with reply length `ℓ`, a quantum
message on `k` qubits prepared by a circuit `c` from `|0^{k+w}⟩` (the last `w` qubits are
discarded) with reply length `ℓ`, or a local sample `i ∈ {0, …, k}` (recorded, as `encNat i`, in
the list of replies). -/
inductive Msg
  | cl : Str → ℕ → Msg
  | qu : (k w : ℕ) → Circ (k + w) → ℕ → Msg
  | samp : ℕ → Msg

/-- Code of a message. -/
def Msg.encode : Msg → Str
  | .cl m l => true :: (encNat l ++ m)
  | .qu k w c l => false :: false :: (encNat k ++ encNat w ++ encNat l ++ encodeGates c)
  | .samp k => false :: true :: encNat k

/-- Quantum work of a message: qubits and gates of its preparation circuit. -/
def Msg.qcost : Msg → ℕ
  | .cl _ _ => 0
  | .qu k w c _ => k + w + c.length
  | .samp _ => 0

/-- A verifier in canonical form (§5.4, p. 33: a seed sampled at the beginning, afterwards
deterministic): a uniform seed of `seedLen` bits, `rounds` messages, the `j`-th computed from the
seed and the replies received so far, and an output computed from the seed and all replies. -/
structure CVer where
  /-- Seed length. -/
  seedLen : ℕ
  /-- Number of messages. -/
  rounds : ℕ
  /-- Next message. -/
  next : Basis seedLen → List Str → Msg
  /-- Output. -/
  out : Basis seedLen → List Str → Str

namespace CVer

/-- The rounds from `fuel` messages before the end, with replies `τ`. -/
def loop (C : CVer) (s : Basis C.seedLen) : ℕ → List Str → VProg Str
  | 0, τ => .ret (C.out s τ)
  | fuel + 1, τ =>
      match C.next s τ with
      | .cl m l => .send m l fun r => C.loop s fuel (τ ++ [r])
      | .qu k w c l => .sendQ k (ptraceSnd (conjM (circuitMatrix c) (zeroDM (k + w)))) l
          fun r => C.loop s fuel (τ ++ [r])
      | .samp k => .samp k fun i => C.loop s fuel (τ ++ [encNat i.val])

/-- The program of a canonical verifier. -/
def toProg (C : CVer) : VProg Str := .coin C.seedLen fun s => C.loop s C.rounds []

/-- The verifier never sends a quantum message. -/
def IsClassical (C : CVer) : Prop := ∀ s τ k w c l, C.next s τ ≠ .qu k w c l

end CVer

/-- Self-delimiting code of a list of strings. -/
def encList (l : List Str) : Str := l.flatMap fun s => encNat s.length ++ s

/-- The machine input for the next message of a verifier with input `inp`, seed `s` and
replies `τ`. -/
def codeNext (lam : ℕ) (inp s : Str) (τ : List Str) : Str :=
  inputCode lam (true :: encList ([inp, s] ++ τ))

/-- The machine input for the output of a verifier. -/
def codeOut (lam : ℕ) (inp s : Str) (τ : List Str) : Str :=
  inputCode lam (false :: encList ([inp, s] ++ τ))

/-- A family of canonical verifiers `V i` (indexed by `i : ι`, run at security parameter
`lamOf i` on input `inpOf i`) is implemented by one multi-stack machine with total running time at
most `B i`: the seed is at most that long, and for every seed and every sequence of replies the
machine (on input `(1^λ, inp, s, τ)`) computes every next message and the output, and its times
for all of them, plus the sizes of the circuits preparing quantum messages, sum to at most
`B i`. -/
def CVer.RunsWithinG {ι : Type} (V : ι → CVer) (lamOf : ι → ℕ) (inpOf : ι → Str)
    (B : ι → ℕ) : Prop :=
  ∃ (f : Str → Str) (T : Str → ℕ), ComputableWithin f T ∧ ∀ i,
    (V i).seedLen ≤ B i ∧
    ∀ (s : Basis (V i).seedLen) (τ : List Str), τ.length = (V i).rounds →
      (∀ j < (V i).rounds,
        f (codeNext (lamOf i) (inpOf i) (toBits s) (τ.take j)) = ((V i).next s (τ.take j)).encode) ∧
      f (codeOut (lamOf i) (inpOf i) (toBits s) τ) = (V i).out s τ ∧
      ((Finset.range (V i).rounds).sum fun j =>
          T (codeNext (lamOf i) (inpOf i) (toBits s) (τ.take j)) +
            ((V i).next s (τ.take j)).qcost) +
        T (codeOut (lamOf i) (inpOf i) (toBits s) τ) ≤ B i

/-- The verifier family `V λ inp` (`inp` collects all its inputs: public input, private input,
error parameter) runs within `B λ inp` (`RunsWithinG` with index `(λ, inp)`). -/
def CVer.RunsWithin (V : ℕ → Str → CVer) (B : ℕ → Str → ℕ) : Prop :=
  CVer.RunsWithinG (fun i : ℕ × Str => V i.1 i.2) Prod.fst Prod.snd fun i => B i.1 i.2

/-- A PPT verifier family: completely classical, total running time polynomial in
`λ + |inp|`. -/
def CVer.IsPPT (V : ℕ → Str → CVer) : Prop :=
  (∀ lam inp, (V lam inp).IsClassical) ∧
    ∃ P : Polynomial ℕ, CVer.RunsWithin V fun lam inp => P.eval (lam + inp.length)

/-- An honest prover family of polynomial size in `λ` and the input length (its initial state
is set separately). -/
def PolySizeIn (S : ℕ → Str → Server) : Prop :=
  ∃ P : Polynomial ℕ, ∀ lam inp, (S lam inp).size ≤ P.eval (lam + inp.length)

/-! ### Boolean circuits and the normal form of §5.4 -/

/-- A Boolean circuit of NAND gates: wires `0 … nIn-1` are the inputs, gate `g` is wire
`nIn + g` and reads two earlier wires; `outs` lists the output wires. The description size is
`size`. -/
structure BoolCirc where
  /-- Number of input bits. -/
  nIn : ℕ
  /-- NAND gates, each reading two wires. -/
  gates : List (ℕ × ℕ)
  /-- Output wires. -/
  outs : List ℕ

namespace BoolCirc

/-- Evaluation on input `x` (padded with `0`/truncated to `nIn` bits; a read of a wire that is
not yet defined gives `0`). -/
def eval (C : BoolCirc) (x : Str) : Str :=
  let inp := List.ofFn fun i : Fin C.nIn => x.getD i false
  let vals := C.gates.foldl (fun acc g => acc ++ [!(acc.getD g.1 false && acc.getD g.2 false)]) inp
  C.outs.map fun o => vals.getD o false

/-- Description size. -/
def size (C : BoolCirc) : ℕ := C.nIn + C.gates.length + C.outs.length

/-- Code. -/
def encode (C : BoolCirc) : Str :=
  encNat C.nIn ++ encNat C.gates.length ++
    C.gates.flatMap (fun g => encNat g.1 ++ encNat g.2) ++ encNat C.outs.length ++
      C.outs.flatMap encNat

end BoolCirc

/-- Decoding of an output `z ∈ Z ∪ {⊥}`: a leading `0` bit means `z` (the rest), anything else
means `⊥` (abort). -/
def decodeOut : Str → Option Str
  | false :: z => some z
  | _ => none

/-- Encoding of an output `z ∈ Z ∪ {⊥}`. -/
def encOut : Option Str → Str
  | some z => false :: z
  | none => [true]

/-- A verifier in the normal form of §5.4 (p. 33): a seed `s` of `seedLen` bits; the prover sends
the messages `m_1, …, m_r` (`r = rounds`, `m_i` of `msgLen (i-1)` bits) and the verifier's `i`-th
message is `f_i(s, m_1, …, m_i)` for `i < r`; its output is `f_r(s, m_1, …, m_r)`, decoded by
`decodeOut`. The functions are Boolean circuits `f (i-1)` on the concatenation of their inputs:
they are the honest computations determined by the public input. -/
structure NFVer where
  /-- Seed length. -/
  seedLen : ℕ
  /-- Number of prover messages `r`. -/
  rounds : ℕ
  /-- Lengths of the prover messages. -/
  msgLen : ℕ → ℕ
  /-- The circuits `f_1, …, f_r` (index `i - 1`). -/
  f : ℕ → BoolCirc

namespace NFVer

/-- The rounds from `fuel` prover messages before the end. -/
def loop (V : NFVer) (s : Basis V.seedLen) : ℕ → List Str → VProg (Option Str)
  | 0, ms => .ret (decodeOut ((V.f (V.rounds - 1)).eval (toBits s ++ ms.flatten)))
  | fuel + 1, ms =>
      .send (if ms.length = 0 then [] else (V.f (ms.length - 1)).eval (toBits s ++ ms.flatten))
        (V.msgLen ms.length) fun m => V.loop s fuel (ms ++ [m])

/-- The program of a normal-form verifier: the first message is empty (the prover speaks
first), then `f_1, …, f_{r-1}`, then the output `f_r`. -/
def toProg (V : NFVer) : VProg (Option Str) := .coin V.seedLen fun s => V.loop s V.rounds []

/-- Code of the honest computations: seed length, number of rounds, message lengths and the
circuits. -/
def desc (V : NFVer) : Str :=
  encNat V.seedLen ++ encNat V.rounds ++
    (List.range V.rounds).flatMap fun i => encNat (V.msgLen i) ++ (V.f i).encode

end NFVer

end ModularQMA

end


