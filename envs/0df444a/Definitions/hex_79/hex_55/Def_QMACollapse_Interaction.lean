-- Prove2me | Definitions.hex_79.hex_55.Def_QMACollapse_Interaction
-- name    : QMACollapse_Interaction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:45:06.778691+00:00
-- url     : https://prove2.me/theorems/7955b580-a5f8-5200-b7bb-3f6a57c5be82
-- title:
--   Interactive quantum protocols (Watrous model), Definition 5.1 clients, QMA verifiers and arguments for QMA (Definition 2.1)
-- statement:
--   **Interaction (§2.1, p. 8).** At one security parameter $\lambda$ and public input $x$, a *client* (verifier) has $n_V$ private qubits, the parties share an $n_M$-qubit message register, and a *server* (prover) has $n_P$ private qubits in an arbitrary initial state (its quantum input, advice and workspace). The client applies a circuit to its qubits and the message register, the server a circuit to the message register and its qubits, alternately for `rounds` server moves; the client ends with a last circuit and measures its output wires. The client's private classical input is written into designated client wires. The semantics of a client (`Client`) is, for every server, private input $w$ and client output $o$, the subnormalized state of the server's register on that branch. Communication is $2\cdot\mathrm{rounds}\cdot n_M$. A non-uniform QPT server family has polynomial size and an arbitrary initial density matrix.
--
--   **Definition 5.1 (p. 19).** A *quantum-succinct, history-independent* client samples a uniform seed $s$ before the interaction; in publicly fixed rounds it sends quantum states $|\psi_j\rangle$ prepared from $s$ alone by circuits $C_j$ in fresh registers ($C_j|0\rangle_Q|0\rangle_W=|\psi_j\rangle_Q|0\rangle_W$); otherwise it sends classical messages determined by $s$, $x$, its private classical input and the classical transcript, measures the server's replies in the computational basis, and outputs a function of the same data. With polynomial $p$: the descriptions of the $C_j$ are computed from $(s,x)$ in time $(|x|+1)p(\lambda)$, and the seed length and total size of the $C_j$ are at most $p(\lambda)$ for instances of polynomially bounded length and all large $\lambda$.
--
--   **QMA (p. 8).** A QMA verifier family for a promise problem $L=(L_{yes},L_{no})$ is generated from $x$ in polynomial time and accepts some witness with probability $\ge 2/3$ on $L_{yes}$ and every witness with probability $\le 1/3$ on $L_{no}$ (the published `QMAPerfectCompleteness.Main` verifiers).
--
--   **Definition 2.1 (p. 8)** and the strengths used in Theorems 1.1, 5.8 and Lemma 5.6:
--   - *Completeness $1-\mathrm{negl}$:* a QPT honest prover (size polynomial in $\lambda+|x|$) given copies of any witness $\rho$ accepted by $V_x$ with probability $\ge 2/3$ is accepted with probability $\ge 1-\mathrm{negl}(\lambda)$, uniformly over instances of length $\le q(\lambda)$ for every polynomial $q$.
--   - *Soundness error $s(\lambda)$:* for every sequence of no-instances of polynomially bounded length and every non-uniform QPT prover with arbitrary initial state, the acceptance probability is $\le s(\lambda)+\mathrm{negl}(\lambda)$ (the negligible function depends on the prover).
--   - *Succinctness with polynomial $p$:* the client is generated from $(1^\lambda,x)$ by a machine in time $(|x|+1)p(\lambda)$ (verifier runtime $|x|\cdot\mathrm{poly}(\lambda)$), and the communication is $\le p(\lambda)$ on instances of polynomially bounded length for all large $\lambda$.
--   - *Efficient client:* generated in polynomial time from $(1^\lambda,x)$.
--
--   **Formalization Note** The Watrous model is general for quantum parties (measurements and classical computation deferred). "Instance and circuit sizes are polynomially bounded in the security parameter" (p. 8) is the reason the communication and Definition 5.1 size bounds are required on instances of length at most $q(\lambda)$, for every polynomial $q$ and all large $\lambda$; the runtime bound holds on every input. The `+1` in $(|x|+1)p(\lambda)$ only matters at $|x|=0$.
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, §2.1, p. 8 (Definition 2.1); §5, p. 19 (Definition 5.1)

import Mathlib
import Definitions.hex_65.hex_e4.Def_QMACollapse_Registers

set_option autoImplicit false

/-!
# Interactive quantum protocols, quantum-succinct history-independent clients, arguments for QMA

Bartusek–Malavolta, arXiv:2609.35633v1, §2.1 (p. 8, Definition 2.1), §5 (p. 19, Definition 5.1).

**Interaction model** (Kitaev–Watrous). At one security parameter and public input, a client
(verifier) has `nV` private qubits, the two parties share a message register of `nM` qubits, and
the server (prover) has `nP` private qubits. The client applies a circuit to its qubits and the
message register; the server applies a circuit to the message register and its qubits; this
alternates for `rounds` server moves, and the client ends with a last circuit and measures its
output wires. Measurements and classical computation are deferred into the circuits (with
polynomial overhead), so this model is fully general for quantum parties; classical messages are
messages the receiver copies (decoheres) at once. The client's private classical input is written
into designated client wires at the start.

`Client` is the semantics of a client: for every server and private input, the classical-quantum
state of (client output, server register) at the end. Watrous clients (`QClient`) and the
quantum-succinct, history-independent clients of Definition 5.1 (`SHIClient`) both give a
`Client`; properties of protocols (completeness, soundness, blindness) are stated on `Client`s,
and efficiency through an implementation.
-/

noncomputable section

namespace QMACollapse

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat PolyTimeComputable PromiseProblem)

/-! ### Servers (provers) -/

/-- A server (prover) for a protocol with an `nM`-qubit message register and `rounds` server
moves: `nP` private qubits, an initial state of them (its quantum input, advice and workspace;
arbitrary), and one circuit on the message register and its qubits per move (the message register
is wires `0 … nM-1`). -/
structure QServer (nM rounds : ℕ) where
  /-- Private qubits. -/
  nP : ℕ
  /-- Initial state of the private qubits. -/
  init : Matrix (Basis nP) (Basis nP) ℂ
  /-- The circuit of each move. -/
  circ : Fin rounds → Circ (nM + nP)

/-- Size of a server: private qubits plus gates. -/
def QServer.size {nM rounds : ℕ} (S : QServer nM rounds) : ℕ := S.nP + circSize S.circ

/-- A non-uniform QPT server (prover) family (§2): polynomial size in `λ`, an arbitrary initial
state of its polynomially many qubits (quantum advice and any input state `ρ`). -/
def IsQPTServer {nM rounds : ℕ → ℕ} (S : (lam : ℕ) → QServer (nM lam) (rounds lam)) : Prop :=
  (∀ lam, IsDensity (S lam).init) ∧ PolyBound fun lam => (S lam).size

/-- The same server with `r` extra reference qubits after its own, which it never touches. -/
def QServer.withRef {nM rounds : ℕ} (S : QServer nM rounds) (r : ℕ)
    (ρ : Matrix (Basis (S.nP + r)) (Basis (S.nP + r)) ℂ) : QServer nM rounds where
  nP := S.nP + r
  init := ρ
  circ j := (S.circ j).map (Instr.mapWires
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩)

/-! ### Client semantics -/

/-- The semantics of a client at one security parameter and public input: the message register
size, the number of server moves, and for every server `S`, private classical input `w` and
classical client output `o`, the subnormalized state of the server's private register at the
end of the interaction on the branch where the client outputs `o`. -/
structure Client where
  /-- Message register size. -/
  nM : ℕ
  /-- Number of server moves (rounds). -/
  rounds : ℕ
  /-- Final classical-quantum state. -/
  run : (S : QServer nM rounds) → Str → Str → Matrix (Basis S.nP) (Basis S.nP) ℂ

/-- The probability that the client outputs `o` against `S` on private input `w`. -/
noncomputable def Client.outProb (K : Client) (S : QServer K.nM K.rounds) (w o : Str) : ℝ :=
  ((K.run S w o).trace).re

/-- The acceptance probability (output `1`, no private input). -/
noncomputable def Client.acceptProb (K : Client) (S : QServer K.nM K.rounds) : ℝ :=
  K.outProb S [] [true]

/-- Total communication: the message register crosses `2 · rounds` times. -/
def Client.comm (K : Client) : ℕ := 2 * K.rounds * K.nM

/-! ### Watrous clients -/

/-- A client given by circuits (the general quantum verifier): `nV` private qubits, the message
register, one circuit per client move (`rounds + 1` moves, the last after the last server move),
the wires receiving its private classical input, and its measured output wires. -/
structure QClient where
  /-- Private qubits. -/
  nV : ℕ
  /-- Message register size. -/
  nM : ℕ
  /-- Number of server moves. -/
  rounds : ℕ
  /-- Client circuits on its qubits (wires `0 … nV-1`) and the message register. -/
  circ : Fin (rounds + 1) → Circ (nV + nM)
  /-- Wires receiving the private classical input. -/
  inW : List (Fin nV)
  /-- Output wires, measured at the end. -/
  outW : List (Fin nV)

namespace QClient

variable (C : QClient)

/-- Client wires inside the joint register `(nV + nM) + nP`. -/
def vEmb (nP : ℕ) : Fin (C.nV + C.nM) ↪ Fin (C.nV + C.nM + nP) := Fin.castAddEmb nP

/-- Server wires (message register, then private) inside the joint register. -/
def pEmb (nP : ℕ) : Fin (C.nM + nP) ↪ Fin (C.nV + C.nM + nP) :=
  ⟨fun i => ⟨C.nV + i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- The joint state at the end, before the output measurement. -/
noncomputable def joint (S : QServer C.nM C.rounds) (w : Str) :
    Matrix (Basis (C.nV + C.nM + S.nP)) (Basis (C.nV + C.nM + S.nP)) ℂ :=
  let vU : Fin (C.rounds + 1) → Matrix _ _ ℂ :=
    fun j => circuitMatrix ((C.circ j).map (Instr.mapWires (C.vEmb S.nP)))
  let pU : Fin C.rounds → Matrix _ _ ℂ :=
    fun j => circuitMatrix ((S.circ j).map (Instr.mapWires (C.pEmb S.nP)))
  let inWj := C.inW.map fun i => C.vEmb S.nP (Fin.castAdd C.nM i)
  let ρ0 := conjM (loadX inWj w) (tensorDM (zeroDM (C.nV + C.nM)) S.init)
  let step : ℕ → Matrix _ _ ℂ := fun k => Nat.rec ρ0
    (fun j ρ => if h : j < C.rounds then
      conjM (pU ⟨j, h⟩) (conjM (vU ⟨j, by omega⟩) ρ) else ρ) k
  conjM (vU (Fin.last C.rounds)) (step C.rounds)

/-- The final classical-quantum state: for client output `o`, the server's private register on
that branch (client and message registers traced out). -/
noncomputable def finalCQ (S : QServer C.nM C.rounds) (w o : Str) :
    Matrix (Basis S.nP) (Basis S.nP) ℂ :=
  let Pr := outcomeProj (C.outW.map fun i => C.vEmb S.nP (Fin.castAdd C.nM i)) o
  ptraceFst (Pr * C.joint S w * Pr)

/-- The semantics of a Watrous client. -/
noncomputable def toClient : Client := ⟨C.nM, C.rounds, fun S w o => C.finalCQ S w o⟩

/-- Size of a Watrous client: qubits plus gates. -/
def size : ℕ := C.nV + C.nM + circSize C.circ

/-- Self-delimiting code of a Watrous client: sizes in unary, the circuits, the wire lists. -/
def encode : Str :=
  encNat C.nV ++ encNat C.nM ++ encNat C.rounds ++
    (List.ofFn fun j => encodeGates (C.circ j)).flatten ++
    encNat C.inW.length ++ C.inW.flatMap (fun i => encNat i.val) ++
    encNat C.outW.length ++ C.outW.flatMap (fun i => encNat i.val)

end QClient

/-- A client family `K λ x` is implemented by Watrous clients generated from `(1^λ, x)` by a
machine running in time at most `(|x| + 1) · B(λ)` (verifier runtime `|x| · poly(λ)`,
Definition 2.1; the `+ 1` only matters at `|x| = 0`). The code lists every qubit and gate of the
client, so the same bound holds for its size. -/
def ImplementedWithinFn (K : ℕ → Str → Client) (B : ℕ → ℕ) : Prop :=
  ∃ V : ℕ → Str → QClient, (∀ lam x, (V lam x).toClient = K lam x) ∧
    ∃ (f : Str → Str) (T : Str → ℕ), ComputableWithin f T ∧
      ∀ lam x, f (inputCode lam x) = (V lam x).encode ∧
        T (inputCode lam x) ≤ (x.length + 1) * B lam

/-- `ImplementedWithinFn` with a polynomial bound `p(λ)`. -/
def ImplementedWithin (K : ℕ → Str → Client) (p : Polynomial ℕ) : Prop :=
  ImplementedWithinFn K p.eval

/-- A client family is efficient (QPT verifier): implemented by Watrous clients generated from
`(1^λ, x)` in polynomial time. -/
def EfficientClient (K : ℕ → Str → Client) : Prop :=
  ∃ V : ℕ → Str → QClient, (∀ lam x, (V lam x).toClient = K lam x) ∧
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam x, f (inputCode lam x) = (V lam x).encode

/-! ### Definition 5.1: quantum-succinct, history-independent clients -/

/-- A client in the form of Definition 5.1 (p. 19), at one security parameter and public input:
it samples a uniform seed `s` of `seedLen` bits before the interaction; in a quantum round `j`
(`qmsg s j = some ψ`) it sends the state `ψ`, prepared from `s` alone, in the message register;
otherwise it sends the classical message `cmsg w s j τ`, a function of its private classical
input `w`, the seed and the transcript `τ` of the server's replies; it measures each reply in the
computational basis; its output is `out w s τ`. -/
structure SHIClient where
  /-- Seed length. -/
  seedLen : ℕ
  /-- Number of server moves. -/
  rounds : ℕ
  /-- Message register size. -/
  nM : ℕ
  /-- Quantum messages (history-independent). -/
  qmsg : Basis seedLen → Fin rounds → Option (Ket nM)
  /-- Classical messages. -/
  cmsg : Str → Basis seedLen → Fin rounds → List Str → Str
  /-- Classical output (acceptance bit, or abort flag and keys). -/
  out : Str → Basis seedLen → List Str → Str

namespace SHIClient

variable (C : SHIClient)

/-- The run from round `j` on, with transcript `τ` and server state `σ`, as a cq state indexed by
the client's output. -/
noncomputable def runFrom (S : QServer C.nM C.rounds) (w : Str) (s : Basis C.seedLen) :
    ℕ → List Str → Matrix (Basis S.nP) (Basis S.nP) ℂ → Str → Matrix (Basis S.nP) (Basis S.nP) ℂ
  | j, τ, σ =>
    if h : j < C.rounds then
      let msg : Matrix (Basis C.nM) (Basis C.nM) ℂ :=
        match C.qmsg s ⟨j, h⟩ with
        | some ψ => pureDM ψ
        | none => basisDM (ofBits C.nM (C.cmsg w s ⟨j, h⟩ τ))
      let ρ := conjM (circuitMatrix (S.circ ⟨j, h⟩)) (tensorDM msg σ)
      fun o => ∑ a : Basis C.nM, runFrom S w s (j + 1) (τ ++ [toBits a]) (projFst a ρ) o
    else fun o => if C.out w s τ = o then σ else 0
  termination_by j => C.rounds - j

/-- The semantics of a Definition 5.1 client (average over the seed). -/
noncomputable def toClient : Client :=
  ⟨C.nM, C.rounds, fun S w o =>
    ((2 : ℂ) ^ C.seedLen)⁻¹ • ∑ s : Basis C.seedLen, C.runFrom S w s 0 [] S.init o⟩

end SHIClient

/-- **Definition 5.1** (quantum-succinctness and history-independence) for a family `C λ x` of
Definition 5.1 clients with polynomial `p`: each `C λ x` is a client whose quantum rounds are publicly
fixed (independent of the seed) and whose quantum messages are prepared in fresh registers by
circuits `C_j` (`C_j |0⟩_Q |0⟩_W = |ψ_j⟩_Q |0⟩_W`) whose descriptions are computed from `(s, x)` in
time at most `(|x| + 1) · p(λ)`; the seed length and the total size of the `C_j` are at most
`p(λ)` ("fixed `poly(λ)`") for instances of polynomially bounded length (§2: "instance and circuit
sizes are polynomially bounded in the security parameter"), for all large `λ`. -/
def SHIClient.IsDef51 (C : ℕ → Str → SHIClient) (p : Polynomial ℕ) : Prop :=
    (∀ q : Polynomial ℕ, ∃ lam₀, ∀ lam ≥ lam₀, ∀ x, x.length ≤ q.eval lam →
      (C lam x).seedLen ≤ p.eval lam) ∧
    (∀ lam x (s s' : Basis (C lam x).seedLen) j,
      ((C lam x).qmsg s j).isSome = ((C lam x).qmsg s' j).isSome) ∧
    ∃ (wk : (lam : ℕ) → (x : Str) → Basis (C lam x).seedLen → Fin (C lam x).rounds → ℕ)
      (prep : (lam : ℕ) → (x : Str) → (s : Basis (C lam x).seedLen) →
        (j : Fin (C lam x).rounds) → Circ ((C lam x).nM + wk lam x s j)),
      (∀ lam x s j ψ, (C lam x).qmsg s j = some ψ →
        act (circuitMatrix (prep lam x s j)) (ketB (zeroBasis _)) =
          tensorKet ψ (ketB (zeroBasis (wk lam x s j)))) ∧
      (∀ q : Polynomial ℕ, ∃ lam₀, ∀ lam ≥ lam₀, ∀ x, x.length ≤ q.eval lam → ∀ s,
        ∑ j, (if ((C lam x).qmsg s j).isSome then (prep lam x s j).length else 0)
          ≤ p.eval lam) ∧
      ∃ (f : Str → Str) (T : Str → ℕ), ComputableWithin f T ∧
        ∀ lam x (s : Basis (C lam x).seedLen),
          f (inputCode lam x ++ toBits s) =
            (List.ofFn fun j => if ((C lam x).qmsg s j).isSome then
              encNat (wk lam x s j) ++ encodeGates (prep lam x s j) else []).flatten ∧
          T (inputCode lam x ++ toBits s) ≤ (x.length + 1) * p.eval lam

/-- A client family satisfies Definition 5.1 with polynomial `p`: it is the semantics of a family
of Definition 5.1 clients satisfying `SHIClient.IsDef51`. -/
def IsSHIWith (K : ℕ → Str → Client) (p : Polynomial ℕ) : Prop :=
  ∃ C : ℕ → Str → SHIClient, (∀ lam x, (C lam x).toClient = K lam x) ∧ SHIClient.IsDef51 C p

/-- Definition 5.1 for some polynomial ("fixed `poly(λ)`"). -/
def IsSHI (K : ℕ → Str → Client) : Prop := ∃ p : Polynomial ℕ, IsSHIWith K p

/-- The client has no private input besides its seed: messages and output ignore `w`. -/
def SHIClient.NoPrivateInput (C : ℕ → Str → SHIClient) : Prop :=
  ∀ lam x (w w' : Str) s j τ, (C lam x).cmsg w s j τ = (C lam x).cmsg w' s j τ ∧
    (C lam x).out w s τ = (C lam x).out w' s τ

/-! ### QMA and arguments for QMA (§2.1, Definition 2.1) -/

/-- `V` is a QMA verifier family for the promise problem `L` (§2.1, p. 8): generated from `x` in
polynomial time, accepting some witness with probability `≥ 2/3` for `x ∈ L_yes` and every
witness with probability `≤ 1/3` for `x ∈ L_no`. `L ∈ QMA` (the published
`QMAPerfectCompleteness.Main.QMA`) iff such a family exists. -/
def IsQMAVerifierFor (L : PromiseProblem) (V : Str → Verifier gatesHP) : Prop :=
  ∃ gen : Str → Str, PolyTimeComputable gen ∧ (∀ x, gen x = (V x).encode) ∧
    (∀ x ∈ L.yes, (V x).AcceptsSomeProof (2 / 3)) ∧
    (∀ x ∈ L.no, (V x).AcceptsAllProofsAtMost (1 / 3))

/-- An honest prover for a client family `K` that receives `copies λ x` copies of an `m x`-qubit
witness: its private register is the copies followed by `work λ x` qubits in `|0⟩`, and it runs
the circuits `circ λ x`, which do not depend on the witness. -/
structure HonestProver (K : ℕ → Str → Client) (m : Str → ℕ) where
  /-- Number of witness copies. -/
  copies : ℕ → Str → ℕ
  /-- Work qubits. -/
  work : ℕ → Str → ℕ
  /-- The circuits. -/
  circ : (lam : ℕ) → (x : Str) →
    Fin (K lam x).rounds → Circ ((K lam x).nM + (copies lam x * m x + work lam x))

/-- The honest prover on witness `ρ`: initial state `ρ^{⊗copies} ⊗ |0^work⟩⟨0^work|`. -/
def HonestProver.server {K : ℕ → Str → Client} {m : Str → ℕ} (H : HonestProver K m) (lam : ℕ)
    (x : Str) (ρ : Matrix (Basis (m x)) (Basis (m x)) ℂ) : QServer (K lam x).nM (K lam x).rounds :=
  ⟨H.copies lam x * m x + H.work lam x, tensorDM (tpowDM ρ (H.copies lam x)) (zeroDM _),
    H.circ lam x⟩

/-- The honest prover is QPT: copies, work qubits and gates bounded by a polynomial in
`λ + |x|`. -/
def HonestProver.IsEfficient {K : ℕ → Str → Client} {m : Str → ℕ} (H : HonestProver K m) :
    Prop :=
  ∃ P : Polynomial ℕ, ∀ lam x,
    H.copies lam x + H.work lam x + circSize (H.circ lam x) ≤ P.eval (lam + x.length)

/-- **Completeness `1 − negl(λ)`** of the client family `K` for `L` with QMA verifier `Vq`: a QPT
honest prover given copies of any witness `ρ` that `Vq x` accepts with probability at least `2/3`
is accepted with probability `1 − negl(λ)`, uniformly over instances of polynomially bounded
length (§2: instance sizes are polynomial in `λ`). -/
def CompleteNegl (K : ℕ → Str → Client) (L : PromiseProblem) (Vq : Str → Verifier gatesHP) :
    Prop :=
  ∃ H : HonestProver K (fun x => (Vq x).proofQubits), H.IsEfficient ∧
    ∀ q : Polynomial ℕ, ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam x, x ∈ L.yes →
      x.length ≤ q.eval lam → ∀ ρ, (Vq x).IsProofState ρ → 2 / 3 ≤ (Vq x).acceptProb ρ →
        1 - μ lam ≤ (K lam x).acceptProb (H.server lam x ρ)

/-- **Soundness error `s(λ)`**: for every sequence of no-instances of polynomially bounded length
and every non-uniform QPT prover with arbitrary initial state, the acceptance probability is at
most `s(λ) + negl(λ)`, the negligible function depending on the prover (§2). -/
def SoundWithin (K : ℕ → Str → Client) (L : PromiseProblem) (s : ℕ → ℝ) : Prop :=
  ∀ xs : ℕ → Str, (∀ lam, xs lam ∈ L.no) → (∃ q : Polynomial ℕ, ∀ lam, (xs lam).length ≤ q.eval lam) →
    ∀ P : (lam : ℕ) → QServer (K lam (xs lam)).nM (K lam (xs lam)).rounds, IsQPTServer P →
      ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam, (K lam (xs lam)).acceptProb (P lam) ≤ s lam + μ lam

/-- **Succinctness** with the polynomial `p` (Definition 2.1): verifier runtime at most
`(|x| + 1) · p(λ)` on every input, and total communication at most `p(λ)` on instances of
polynomially bounded length (§2: "instance and circuit sizes are polynomially bounded in the
security parameter") for all large `λ`. -/
def Succinct (K : ℕ → Str → Client) (p : Polynomial ℕ) : Prop :=
  (∀ q : Polynomial ℕ, ∃ lam₀, ∀ lam ≥ lam₀, ∀ x, x.length ≤ q.eval lam →
    (K lam x).comm ≤ p.eval lam) ∧ ImplementedWithin K p

/-- Self-delimiting code of a list of strings. -/
def encList (l : List Str) : Str := l.flatMap fun s => encNat s.length ++ s

/-- The classical part of a Definition 5.1 client family (next messages and output) is computed by
one machine, uniformly in the public input `x`, in time at most `(m + 1) · p(λ)` on inputs of
length `m` (§5, Lemma 5.7: "the public input `x` specifies the classical next-message and decision
algorithms with description size `O(|x|)`"). The input lists `x`, the private input, the seed, the
round and the transcript; a leading bit selects next message (`1`) or output (`0`). -/
def ClassicalWithin (C : ℕ → Str → SHIClient) (p : Polynomial ℕ) : Prop :=
  ∃ (f : Str → Str) (T : Str → ℕ), ComputableWithin f T ∧
    (∀ lam x w (s : Basis (C lam x).seedLen) (j : Fin (C lam x).rounds) τ,
      let c := inputCode lam (true :: encList ([x, w, toBits s, encNat j.val] ++ τ))
      f c = (C lam x).cmsg w s j τ ∧ T c ≤ (c.length + 1) * p.eval lam) ∧
    (∀ lam x w (s : Basis (C lam x).seedLen) τ,
      let c := inputCode lam (false :: encList ([x, w, toBits s] ++ τ))
      f c = (C lam x).out w s τ ∧ T c ≤ (c.length + 1) * p.eval lam)

end QMACollapse

end


