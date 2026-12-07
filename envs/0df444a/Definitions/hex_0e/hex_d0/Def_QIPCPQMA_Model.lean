-- Prove2me | Definitions.hex_0e.hex_d0.Def_QIPCPQMA_Model
-- name    : QIPCPQMA_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:51.745684+00:00
-- url     : https://prove2.me/theorems/0ed0385f-f88e-54a7-8dfc-9ab06531d842
-- title:
--   Quantum interactive PCP systems and the class $\mathrm{QIPCP}(r,\ell,q)$
-- statement:
--   **Definition 4.1 (qIPCP system).** For an instance $x$ of size $n$ and $h=m(n)/2$ ($m$ non-decreasing and even), the verifier is a sequence of quantum algorithms $V_1,\dots,V_{h+1}$. The verifier initially holds the witness register $\mathsf W=(\mathsf W_1,\dots,\mathsf W_h)$; the prover holds a private register $\mathsf P$. In round $i\le h$ the verifier, holding the prover's previous messages $\mathsf R_1,\dots,\mathsf R_{i-1}$ and the unsent blocks $\mathsf W_i,\dots,\mathsf W_h$, applies $V_i$ and sends the witness block $\mathsf W_i$ and a classical message $\mathsf J_i$; the prover applies a channel on $(\mathsf W_i,\mathsf J_i,\mathsf P)$ and answers with $\mathsf R_i$. A block once sent is never returned, and the verifier never returns prover messages. After $V_{h+1}$ the first bit of $\mathsf J_{h+1}$ is the decision. The communication complexity is $\sum_{i\le h}(|\mathsf R_i|+|\mathsf J_i|+|\mathsf W_i|)$; the query complexity is the number of qubits of $\mathsf R_1,\dots,\mathsf R_{i-1},\mathsf W_i,\dots,\mathsf W_h$ accessed by $V_i$, summed over $i$.
--
--   **Definition 4.2.** Completeness $c$: on every yes-instance some witness $|\psi\rangle_{\mathsf W}$, with $\mathsf P$ in $|0\rangle$, and some prover strategy are accepted with probability at least $c$. Soundness $s$: on every no-instance every state on $\mathsf W\otimes\mathsf P$ (possibly entangled) and every prover strategy are accepted with probability at most $s$.
--
--   **Definition 4.3.** $\mathrm{QIPCP}(r,\ell,q)$ is the class of promise problems with an $r$-message qIPCP system of communication $\ell$ and query complexity $q$, for some constants $0\le s<c\le1$. The mission also defines the same class with explicit thresholds $c,s$.
--
--   **Formalization Note**
--   1. The verifier has a private workspace register, never sent and not counted in the communication (the register signature of Definition 4.1 has none, but the protocol of Definition 10.2 keeps private coins across rounds). Within a round it is quantum; at the end of every round it is copied in the computational basis into a record register that nobody acts on again, so the memory carried from one round to the next is classical: the private classical registers of the Section 1.1 model (PDF 4-5), which Section 4 calls equivalent. As in Definition 4.1, $V_i$ acts only on its own outgoing message $\mathsf J_i$ (the decision qubit only in the last round), on $\mathsf R_1,\dots,\mathsf R_{i-1}$ and on the unsent blocks.
--   2. Each $V_i$ is a circuit over the universal gate set $\{H,\Lambda(P)\}$ of the published QMA definition; one polynomial-time machine maps $x$ to the code of all circuits, register sizes in unary. Measurements are deferred and classical messages are computational-basis copies of $\mathsf J_i$.
--   3. The prover's register has any finite dimension $d$; its channels are written as unitaries on $\mathsf P$, the blocks and message copies received so far and the fresh register $\mathsf R_i$ (Stinespring form).
--   4. $\mathsf J_{h+1}$ is reduced to the decision qubit; its other bits are never sent.
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, pp. 20-21, PDF 23-24, Section 4, Definitions 4.1-4.3

import Definitions.hex_ac.hex_95.Def_QIPCPQMA_CSS
import Definitions.hex_ef.hex_a0.Def_QMAPerfectCompleteness_Main_Classes

/-!
# Quantum interactive probabilistically checkable proofs: the model and the class `QIPCP`

Baocheng Sun, Thomas Vidick, *Probabilistically Checking Quantum Proofs, with Interaction*,
arXiv:2606.09588v1, Section 4, Definitions 4.1–4.3 (pp. 20–21, PDF 23–24).

**Registers.** For an instance `x` with `h = m(|x|)/2`, the verifier's registers are a private
workspace of `a` qubits (never sent, not counted as communication), the decision qubit (the first
bit of `J_{h+1}`), the classical message registers `J_1, …, J_h`, the prover's message registers
`R_1, …, R_h` and the witness registers `W_1, …, W_h`, plus, for each round `k < h`, a record
register `Pc_k` of `a` qubits that no one ever acts on again. The prover holds a private register
`P` of any finite dimension `d`. All verifier registers start in `|0⟩` except `W = (W_1, …, W_h)`,
which holds the witness.

**Rounds** (0-based `k = 0, …, h`, the paper's `V_{k+1}`). The verifier applies the circuit
`V_k` (over the universal gate set `{H, Λ(P)}`) to its private workspace, its outgoing message
register `J_k` (for `k < h`) or the decision qubit (for `k = h`), the prover messages `R_j` already
received (`j < k`) and the witness blocks not yet sent (`W_j`, `j ≥ k`). For `k < h` it then copies
its private workspace into the record `Pc_k` (a computational-basis copy: the memory carried to the
next round is classical, the private classical registers of Section 1.1, PDF 4–5) and sends `W_k`
and a classical copy `Jc_k` of `J_k` (computational-basis copy, so the message is classical) to the
prover, who applies a unitary on
`P`, all witness blocks and message copies received so far, and the fresh register `R_k`
(Stinespring form of the channel `P_{k+1}`; the blocks `W_j` it has received are never returned).
After `V_h` the decision qubit is measured; `1` means accept.

**Resources.** Communication `∑_{k<h} (|J_k| + |R_k| + |W_k|)`; queries: the number of qubits of
`R_j` (`j < k`) and `W_j` (`j ≥ k`) touched by `V_k`, summed over `k`.
-/

namespace QIPCPQMA

open Matrix
open QAlgorithms.Complexity (Str encNat PolyTimeComputable PromiseProblem)
open QMAPerfectCompleteness.Main (GateSet gatesHP)

/-- A gate of the gate set `G` placed on distinct wires of a register indexed by `ι`. -/
structure GInstr (G : GateSet) (ι : Type) where
  /-- Which gate of `G`. -/
  gate : Fin G.length
  /-- The wires it acts on. -/
  targets : Fin (G.get gate).arity ↪ ι

/-- The matrix of an instruction: the gate on its target wires, the identity elsewhere. -/
noncomputable def GInstr.matrix {G : GateSet} {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : GInstr G ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  Matrix.of fun y x =>
    if ∀ w, (∀ a, i.targets a ≠ w) → y w = x w then
      (G.get i.gate).matrix (y ∘ i.targets) (x ∘ i.targets)
    else 0

/-- The unitary of a circuit; the head of the list acts first. -/
noncomputable def ginstrCircuit {G : GateSet} {ι : Type} [Fintype ι] [DecidableEq ι] :
    List (GInstr G ι) → Matrix (ι → Bool) (ι → Bool) ℂ
  | [] => 1
  | g :: gs => ginstrCircuit gs * g.matrix

/-- The verifier-side wires: private workspace `Fin a`, the decision qubit, `J_k`, the copies
`Jc_k` sent to the prover, `R_k`, `W_k` (`k ∈ Fin h`), and the records `Pc_k` of the private
workspace (`Fin h × Fin a`). -/
abbrev Wire (h a : ℕ) (jS rS wS : Fin h → ℕ) : Type :=
  Fin a ⊕ Unit ⊕ (Σ i, Fin (jS i)) ⊕ (Σ i, Fin (jS i)) ⊕ (Σ i, Fin (rS i)) ⊕
    ((Σ i, Fin (wS i)) ⊕ (Fin h × Fin a))

section Wires

variable {h a : ℕ} {jS rS wS : Fin h → ℕ}

/-- The wires the verifier's round-`k` circuit may act on (`k = 0, …, h`): the private workspace,
its outgoing message `J_k` (the decision qubit, the first bit of `J_{h+1}`, when `k = h`), `R_j`
(`j < k`) and `W_j` (`j ≥ k`). -/
def verifierMay (k : ℕ) : Wire h a jS rS wS → Prop
  | .inl _ => True
  | .inr (.inl _) => k = h
  | .inr (.inr (.inl ⟨i, _⟩)) => i.val = k
  | .inr (.inr (.inr (.inl _))) => False
  | .inr (.inr (.inr (.inr (.inl ⟨i, _⟩)))) => i.val < k
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨i, _⟩))))) => k ≤ i.val
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => False

/-- The verifier-side wires the prover's round-`k` unitary may act on (`k = 0, …, h − 1`):
`Jc_j`, `W_j` for `j ≤ k` (received so far) and `R_k`. -/
def proverMay (k : ℕ) : Wire h a jS rS wS → Prop
  | .inl _ => False
  | .inr (.inl _) => False
  | .inr (.inr (.inl _)) => False
  | .inr (.inr (.inr (.inl ⟨i, _⟩))) => i.val ≤ k
  | .inr (.inr (.inr (.inr (.inl ⟨i, _⟩)))) => i.val = k
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨i, _⟩))))) => i.val ≤ k
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => False

/-- The wires whose accesses by `V_k` count as queries: `R_j` (`j < k`) and `W_j` (`j ≥ k`). -/
def isQueryWire (k : ℕ) : Wire h a jS rS wS → Prop
  | .inr (.inr (.inr (.inr (.inl ⟨i, _⟩)))) => i.val < k
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨i, _⟩))))) => k ≤ i.val
  | _ => False

/-- The witness wires `W`. -/
def isWitnessWire : Wire h a jS rS wS → Prop
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => True
  | _ => False

/-- The decision qubit (first bit of `J_{h+1}`). -/
def decWire : Wire h a jS rS wS := .inr (.inl ())

/-- Self-delimiting code of a wire. -/
def encWire : Wire h a jS rS wS → Str
  | .inl j => encNat 0 ++ encNat j.val
  | .inr (.inl _) => encNat 1
  | .inr (.inr (.inl ⟨i, j⟩)) => encNat 2 ++ encNat i.val ++ encNat j.val
  | .inr (.inr (.inr (.inl ⟨i, j⟩))) => encNat 3 ++ encNat i.val ++ encNat j.val
  | .inr (.inr (.inr (.inr (.inl ⟨i, j⟩)))) => encNat 4 ++ encNat i.val ++ encNat j.val
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨i, j⟩))))) => encNat 5 ++ encNat i.val ++ encNat j.val
  | .inr (.inr (.inr (.inr (.inr (.inr (i, j)))))) => encNat 6 ++ encNat i.val ++ encNat j.val

/-- The classical copies performed at the end of round `k < h`: `Jc_k ⊕= J_k` (the message sent)
and `Pc_k ⊕= private workspace` (the record that makes the verifier's memory classical). -/
def copyMap (k : Fin h) (y : Wire h a jS rS wS → Bool) : Wire h a jS rS wS → Bool
  | .inr (.inr (.inr (.inl ⟨i, j⟩))) =>
      if i = k then xor (y (.inr (.inr (.inr (.inl ⟨i, j⟩)))))
        (y (.inr (.inr (.inl ⟨i, j⟩)))) else y (.inr (.inr (.inr (.inl ⟨i, j⟩))))
  | .inr (.inr (.inr (.inr (.inr (.inr (i, j)))))) =>
      if i = k then xor (y (.inr (.inr (.inr (.inr (.inr (.inr (i, j)))))))) (y (.inl j))
      else y (.inr (.inr (.inr (.inr (.inr (.inr (i, j)))))))
  | w => y w

end Wires

/-- An `m`-message qIPCP verifier for one instance (Definition 4.1), with `m = 2h`: register
sizes and the circuits `V_0, …, V_h` (the paper's `V_1, …, V_{h+1}`), each acting only on the
wires it holds at that time. -/
structure QIPCPVerifier where
  /-- `h = m/2`. -/
  h : ℕ
  /-- Size of the private workspace. -/
  a : ℕ
  /-- Sizes of `J_k`, `R_k`, `W_k`. -/
  jS : Fin h → ℕ
  rS : Fin h → ℕ
  wS : Fin h → ℕ
  /-- The verifier's circuits. -/
  circ : Fin (h + 1) → List (GInstr gatesHP (Wire h a jS rS wS))
  /-- `V_k` acts only on wires the verifier holds in round `k`. -/
  respects : ∀ k, ∀ g ∈ circ k, ∀ t, verifierMay k.val (g.targets t)

namespace QIPCPVerifier

variable (V : QIPCPVerifier)

/-- The verifier-side wires of `V`. -/
abbrev Wires := Wire V.h V.a V.jS V.rS V.wS

/-- Computational basis of the verifier-side wires. -/
abbrev Cfg := V.Wires → Bool

/-- Index set of the witness qubits `W = (W_1, …, W_h)`. -/
abbrev WitIdx := Σ i : Fin V.h, Fin (V.wS i)

/-- The witness part of a configuration. -/
def witnessPart (y : V.Cfg) : V.WitIdx → Bool :=
  fun iw => y (.inr (.inr (.inr (.inr (.inr (.inl iw))))))

/-- An operator on the verifier-side wires, tensored with the identity on `P = ℂ^d`. -/
noncomputable def lift (d : ℕ) (A : Matrix V.Cfg V.Cfg ℂ) :
    Matrix (V.Cfg × Fin d) (V.Cfg × Fin d) ℂ :=
  Matrix.of fun yq xp => A yq.1 xp.1 * if yq.2 = xp.2 then 1 else 0

/-- The permutation matrix of `copyMap k` (the copies `Jc_k ⊕= J_k`, `Pc_k ⊕= workspace`). -/
def copyMat (k : Fin V.h) : Matrix V.Cfg V.Cfg ℂ :=
  Matrix.of fun y' y => if y' = copyMap k y then 1 else 0

/-- The prover's round-`k` unitary acts only on `P` and on the wires `proverMay k`:
`U = U' ⊗ I` with `U'` acting on `P` and those wires. -/
def ProverLocal (d : ℕ) (k : Fin V.h) (U : Matrix (V.Cfg × Fin d) (V.Cfg × Fin d) ℂ) : Prop := by
  classical
  exact ∃ U' : Matrix (({w : V.Wires // proverMay k.val w} → Bool) × Fin d)
      (({w : V.Wires // proverMay k.val w} → Bool) × Fin d) ℂ,
    ∀ y q x p, U (y, q) (x, p) =
      if ∀ w, ¬ proverMay k.val w → y w = x w then U' (fun w => y w.1, q) (fun w => x w.1, p)
      else 0

/-- A prover strategy with private register `P = ℂ^d`: one unitary per round, each local. -/
def Strategy (d : ℕ) : Type :=
  {U : Fin V.h → Matrix (V.Cfg × Fin d) (V.Cfg × Fin d) ℂ //
    ∀ k, U k ∈ Matrix.unitaryGroup (V.Cfg × Fin d) ℂ ∧ V.ProverLocal d k (U k)}

/-- The initial state: the witness state `φ` on `W ⊗ P`, every other verifier wire `|0⟩`. -/
noncomputable def initState (d : ℕ) (φ : (V.WitIdx → Bool) × Fin d → ℂ) : V.Cfg × Fin d → ℂ := by
  classical
  exact fun yp => if ∀ w, ¬ isWitnessWire w → yp.1 w = false then φ (V.witnessPart yp.1, yp.2)
    else 0

/-- The state after the verifier's and prover's actions of rounds `0, …, k − 1`. -/
noncomputable def runUpTo (d : ℕ) (S : V.Strategy d) (φ : (V.WitIdx → Bool) × Fin d → ℂ) :
    ℕ → V.Cfg × Fin d → ℂ
  | 0 => V.initState d φ
  | k + 1 =>
      if hk : k < V.h then
        S.1 ⟨k, hk⟩ *ᵥ (V.lift d (V.copyMat ⟨k, hk⟩) *ᵥ
          (V.lift d (ginstrCircuit (V.circ ⟨k, Nat.lt_succ_of_lt hk⟩)) *ᵥ runUpTo d S φ k))
      else runUpTo d S φ k

/-- The final state, after `V_h`. -/
noncomputable def finalState (d : ℕ) (S : V.Strategy d) (φ : (V.WitIdx → Bool) × Fin d → ℂ) :
    V.Cfg × Fin d → ℂ :=
  V.lift d (ginstrCircuit (V.circ (Fin.last V.h))) *ᵥ V.runUpTo d S φ V.h

/-- The acceptance probability: the probability that the decision qubit is measured as `1`. -/
noncomputable def accProb (d : ℕ) (S : V.Strategy d) (φ : (V.WitIdx → Bool) × Fin d → ℂ) : ℝ :=
  ∑ yp, if yp.1 decWire then ‖V.finalState d S φ yp‖ ^ 2 else 0

/-- Communication complexity `∑_{k<h} (|J_k| + |R_k| + |W_k|)` (qubits). -/
def comm : ℕ := ∑ k, (V.jS k + V.rS k + V.wS k)

/-- Query complexity: the number of qubits of `R_j` (`j < k`) and `W_j` (`j ≥ k`) acted on by
`V_k`, summed over `k = 0, …, h`. -/
noncomputable def queries : ℕ := by
  classical
  exact ∑ k : Fin (V.h + 1), (Finset.univ.filter fun w : V.Wires =>
    isQueryWire k.val w ∧ ∃ g ∈ V.circ k, ∃ t, g.targets t = w).card

/-- Self-delimiting code of the verifier: sizes in unary, then the circuits. -/
noncomputable def encode : Str :=
  encNat V.h ++ encNat V.a ++
    (List.ofFn fun i => encNat (V.jS i) ++ encNat (V.rS i) ++ encNat (V.wS i)).flatten ++
    (List.ofFn fun k => encNat (V.circ k).length ++
      (V.circ k).flatMap fun g =>
        encNat g.gate.val ++ (List.ofFn fun t => encWire (g.targets t)).flatten).flatten

/-- Completeness at threshold `c` (Definition 4.2): some witness `|ψ⟩_W`, together with `|0⟩_P`
and some prover strategy, is accepted with probability at least `c`. -/
def CompleteAt (c : ℝ) : Prop :=
  ∃ ψ : (V.WitIdx → Bool) → ℂ, nsq ψ = 1 ∧ ∃ (d : ℕ) (S : V.Strategy (d + 1)),
    c ≤ V.accProb (d + 1) S (fun yp => ψ yp.1 * if yp.2 = 0 then 1 else 0)

/-- Soundness at threshold `s` (Definition 4.2): for every finite dimension of `P`, every state
on `W ⊗ P` (possibly entangled) and every prover strategy, the acceptance probability is at
most `s`. -/
def SoundAt (s : ℝ) : Prop :=
  ∀ (d : ℕ) (φ : (V.WitIdx → Bool) × Fin d → ℂ), nsq φ = 1 → ∀ S : V.Strategy d,
    V.accProb d S φ ≤ s

end QIPCPVerifier

/-- Definitions 4.1–4.3 with explicit completeness and soundness thresholds `c` and `s`: the
promise problems with a uniformly generated `msgs`-message qIPCP system with communication
complexity `comm`, query complexity `qry`, completeness `c` and soundness `s`. The message count
`msgs` is non-decreasing, positive and even; one polynomial-time algorithm maps every instance
`x` to the code of the verifier `V_x` (sizes in unary), so all circuits have polynomial size. -/
def QIPCPWith (c s : ℝ) (msgs comm qry : ℕ → ℕ) : Set PromiseProblem :=
  {L | Monotone msgs ∧ (∀ n, 0 < msgs n ∧ Even (msgs n)) ∧
    ∃ (V : Str → QIPCPVerifier) (gen : Str → Str), PolyTimeComputable gen ∧
      (∀ x, gen x = (V x).encode) ∧ (∀ x, 2 * (V x).h = msgs x.length) ∧
      (∀ x, (V x).comm ≤ comm x.length) ∧ (∀ x, (V x).queries ≤ qry x.length) ∧
      (∀ x ∈ L.yes, (V x).CompleteAt c) ∧ (∀ x ∈ L.no, (V x).SoundAt s)}

/-- Definition 4.3: `QIPCP(r, l, q)`, with constants `c ∈ (0, 1]`, `s ∈ [0, c)` (Definition 4.2). -/
def QIPCP (msgs comm qry : ℕ → ℕ) : Set PromiseProblem :=
  {L | ∃ c s : ℝ, 0 ≤ s ∧ s < c ∧ c ≤ 1 ∧ L ∈ QIPCPWith c s msgs comm qry}

end QIPCPQMA


