-- Prove2me | Definitions.hex_51.hex_ed.Def_QuantumUC_TwoPartyCom
-- name    : QuantumUC_TwoPartyCom
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:27.107655+00:00
-- url     : https://prove2.me/theorems/51ed4db1-aaef-5af6-b557-73740aee72dd
-- title:
--   Classical two-party protocols in the commitment-hybrid model, honest executions and views (Lemma 29)
-- statement:
--   A classical two-party protocol in the commitment-hybrid model: each party draws random choices $\omega$ (any distribution), gets an input bit, and in each of its turns (alternating, Alice first, `rounds k` turns) computes from input, $\omega$ and the events seen so far a list of actions: send a message, commit to a value, open one of its commitments. The other party receives the message, `committed j`, or $(\texttt{open},j,x)$. At the end each party outputs a bit computed from input, $\omega$ and its events. The **view** of a party is (input, $\omega$, all messages sent and received, including those to and from the commitment functionality), as defined in Lemma 29. `correctProb`: probability that both outputs equal $a\cdot b$ in the honest execution; `statDist`: $\frac12\sum_v|P(v)-Q(v)|$.
--
--   **Formalization Note** Turn alternation with any number of actions per turn (including none) covers every protocol with a bounded number of messages.
-- source:
--   arXiv:0910.2912v1, Lemma 29, p. 27

import Mathlib
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic

set_option autoImplicit false

noncomputable section
open Classical

/-!
# Classical two-party protocols in the commitment-hybrid model, honest executions and views
(Lemma 29, p. 27)

Unruh, arXiv:0910.2912v1, Lemma 29: "There is no classical two-party protocol (that runs in a
polynomial number of rounds) in the commitment-hybrid model that has the following properties: …
In all three cases we assume that Alice and Bob honestly follow the protocol (i.e., Alice and Bob
are honest-but-curious). The view of a party consists of all messages sent and received by that
party together with its input and random choices."

Model (reading):
* A protocol is a pair of programs (Alice = `false`, Bob = `true`). Party `p` draws its random
  choices `ω` from a distribution `tapeLaw p k` on an arbitrary type, gets its input bit, and in each
  of its turns computes, from its input, `ω` and the events it has seen so far, a list of actions:
  send a message to the other party, commit to a value (an instance of the commitment
  functionality, sender = `p`), or open its `j`-th commitment. Turns alternate, Alice first, for
  `rounds k` turns (a party may send any number of actions, including none, per turn). At the end
  each party outputs a bit computed from its input, `ω` and its events.
* The commitment functionality: a commitment by `p` yields `committed j` to the other party; opening
  commitment `j` (if it exists) yields `(open, j, x)` to the other party.
* The view of `p` is `(input, ω, events)`, the events being all messages sent and received
  (including those to and from the commitment functionality), in order.
* Statistical distance `½ Σ_v |P(v) − Q(v)|`.
-/

namespace QuantumUC

/-- An action of a party in its turn. -/
inductive ComAction
  /-- Send the message `m` to the other party. -/
  | send (m : Str)
  /-- Commit to `x` (new commitment instance). -/
  | commit (x : Str)
  /-- Open the party's own `j`-th commitment. -/
  | reveal (j : ℕ)

/-- An event in a party's view. -/
inductive ComEvent
  /-- The party performed the action. -/
  | sent (a : ComAction)
  /-- Message `m` received from the other party. -/
  | recv (m : Str)
  /-- `committed` received for the other party's `j`-th commitment. -/
  | committed (j : ℕ)
  /-- `(open, x)` received for the other party's `j`-th commitment. -/
  | opened (j : ℕ) (x : Str)

/-- A classical two-party protocol in the commitment-hybrid model (party `false` = Alice, `true` =
Bob). -/
structure ComProtocol where
  /-- The type of random choices of party `p` at security parameter `k`. -/
  Tape : Bool → ℕ → Type
  /-- Their distribution. -/
  tapeLaw : (p : Bool) → (k : ℕ) → PMF (Tape p k)
  /-- Number of turns. -/
  rounds : ℕ → ℕ
  /-- Next actions of `p` from (input, random choices, events so far). -/
  next : (p : Bool) → (k : ℕ) → Bool → Tape p k → List ComEvent → List ComAction
  /-- Output of `p` from (input, random choices, all events). -/
  out : (p : Bool) → (k : ℕ) → Bool → Tape p k → List ComEvent → Bool

/-- The state of an honest execution: both parties' events and committed values. -/
structure ComExecState where
  /-- Alice's events. -/
  evA : List ComEvent
  /-- Bob's events. -/
  evB : List ComEvent
  /-- Alice's committed values. -/
  comA : List Str
  /-- Bob's committed values. -/
  comB : List Str

/-- Perform one action of Alice (`fromA = true`) or Bob. -/
def applyComAction (fromA : Bool) (s : ComExecState) : ComAction → ComExecState
  | .send m =>
      if fromA then { s with evA := s.evA ++ [.sent (.send m)], evB := s.evB ++ [.recv m] }
      else { s with evB := s.evB ++ [.sent (.send m)], evA := s.evA ++ [.recv m] }
  | .commit x =>
      if fromA then
        { s with evA := s.evA ++ [.sent (.commit x)], evB := s.evB ++ [.committed s.comA.length],
                 comA := s.comA ++ [x] }
      else
        { s with evB := s.evB ++ [.sent (.commit x)], evA := s.evA ++ [.committed s.comB.length],
                 comB := s.comB ++ [x] }
  | .reveal j =>
      if fromA then
        { s with evA := s.evA ++ [.sent (.reveal j)],
                 evB := s.evB ++ (match s.comA[j]? with | some x => [.opened j x] | none => []) }
      else
        { s with evB := s.evB ++ [.sent (.reveal j)],
                 evA := s.evA ++ (match s.comB[j]? with | some x => [.opened j x] | none => []) }

/-- The honest execution after `t` turns, inputs `a` (Alice) and `b` (Bob), random choices `ωA, ωB`. -/
def runCom (P : ComProtocol) (k : ℕ) (a b : Bool) (ωA : P.Tape false k) (ωB : P.Tape true k) :
    ℕ → ComExecState
  | 0 => ⟨[], [], [], []⟩
  | t + 1 =>
      let s := runCom P k a b ωA ωB t
      if t % 2 = 0 then (P.next false k a ωA s.evA).foldl (applyComAction true) s
      else (P.next true k b ωB s.evB).foldl (applyComAction false) s

/-- The joint distribution of the random choices. -/
def tapes (P : ComProtocol) (k : ℕ) : PMF (P.Tape false k × P.Tape true k) :=
  (P.tapeLaw false k).bind (fun ωA => (P.tapeLaw true k).map (fun ωB => (ωA, ωB)))

/-- Alice's view `(a, ω_A, events)` in the honest execution on inputs `(a, b)`. -/
def viewA (P : ComProtocol) (k : ℕ) (a b : Bool) : PMF (Bool × P.Tape false k × List ComEvent) :=
  (tapes P k).map (fun ω => (a, ω.1, (runCom P k a b ω.1 ω.2 (P.rounds k)).evA))

/-- Bob's view `(b, ω_B, events)` in the honest execution on inputs `(a, b)`. -/
def viewB (P : ComProtocol) (k : ℕ) (a b : Bool) : PMF (Bool × P.Tape true k × List ComEvent) :=
  (tapes P k).map (fun ω => (b, ω.2, (runCom P k a b ω.1 ω.2 (P.rounds k)).evB))

/-- The probability that both Alice's and Bob's outputs equal `a · b`. -/
def correctProb (P : ComProtocol) (k : ℕ) (a b : Bool) : ℝ :=
  ((tapes P k).map (fun ω =>
    let s := runCom P k a b ω.1 ω.2 (P.rounds k)
    decide (P.out false k a ω.1 s.evA = (a && b) ∧ P.out true k b ω.2 s.evB = (a && b)))) true
  |>.toReal

/-- Statistical distance `½ Σ_v |P(v) − Q(v)|`. -/
def statDist {α : Type} (P Q : PMF α) : ℝ := (1 / 2) * ∑' v : α, |(P v).toReal - (Q v).toReal|

end QuantumUC


