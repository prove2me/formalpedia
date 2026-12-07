-- Prove2me | Definitions.hex_af.hex_fe.Def_P01B_StandardCircuitDAG
-- name    : P01B_StandardCircuitDAG
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-06T15:55:53.255912+00:00
-- url     : https://prove2.me/theorems/affe6ecf-7ca8-5b20-ac68-e32d929ebb62
-- title:
--   Topologically ordered bounded-fan-in Boolean DAG circuits
-- statement:
--   A circuit is a topologically ordered list of constant, negation, conjunction, and disjunction gates, with input wires shared and internal outputs referenced by wire index. Circuit validity enforces that every gate only uses inputs or earlier outputs. The cover predicate includes size, zero false-positive, and p-fraction coverage requirements for each specified residual set.
-- source:
--   Formalization of recorded research item P01-B (event P01:v3:20261206T022600Z:01). This package formalizes its conditional residual-cover construction and makes the empty-language constant-false case explicit; it does not claim the covering hypothesis for any broader class of languages.

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

namespace StandardDAG

/-- Gates have fan-in at most two; repeated wire references encode DAG fan-out. -/
inductive Gate where
  | const (b : Bool)
  | neg (a : Nat)
  | conj (a b : Nat)
  | disj (a b : Nat)
  deriving DecidableEq

def wire (n : Nat) (input : Fin n → Bool) (values : List Bool) (w : Nat) : Bool :=
  if h : w < n then input ⟨w, h⟩ else values.getD (w - n) false

def Gate.eval (n : Nat) (input : Fin n → Bool) (values : List Bool) : Gate → Bool
  | .const b => b
  | .neg a => !(wire n input values a)
  | .conj a b => wire n input values a && wire n input values b
  | .disj a b => wire n input values a || wire n input values b

/-- Evaluate a topologically ordered gate list, appending each output once. -/
def run (n : Nat) (input : Fin n → Bool) :
    List Bool → List Gate → List Bool
  | values, [] => values
  | values, g :: gs => run n input (values ++ [g.eval n input values]) gs

structure Circuit (n : Nat) where
  gates : List Gate
  output : Nat

def Circuit.size {n : Nat} (c : Circuit n) : Nat := c.gates.length

def Circuit.eval {n : Nat} (c : Circuit n) (input : Fin n → Bool) : Bool :=
  wire n input (run n input [] c.gates) c.output

def shiftWire (n offset w : Nat) : Nat :=
  if w < n then w else w + offset

def shiftGate (n offset : Nat) : Gate → Gate
  | .const b => .const b
  | .neg a => .neg (shiftWire n offset a)
  | .conj a b => .conj (shiftWire n offset a) (shiftWire n offset b)
  | .disj a b => .disj (shiftWire n offset a) (shiftWire n offset b)

def Gate.validAt (n i : Nat) : Gate → Prop
  | .const _ => True
  | .neg a => a < n + i
  | .conj a b => a < n + i ∧ b < n + i
  | .disj a b => a < n + i ∧ b < n + i

def GateListValid (n : Nat) : Nat → List Gate → Prop
  | _, [] => True
  | i, g :: gs => g.validAt n i ∧ GateListValid n (i + 1) gs

def Circuit.Valid {n : Nat} (c : Circuit n) : Prop :=
  GateListValid n 0 c.gates ∧ c.output < n + c.gates.length

/-- Disjoint union of internal gates, sharing input wires and appending one OR gate. -/
def orMerge {n : Nat} (a b : Circuit n) : Circuit n :=
  let offset := a.gates.length
  let all := a.gates ++ b.gates.map (shiftGate n offset) ++
    [.disj a.output (shiftWire n offset b.output)]
  ⟨all, n + a.gates.length + b.gates.length⟩

def CoverSpec {n : Nat} (L : Finset (Fin n → Bool)) (S : Nat) (p : ℝ)
    (T : Finset (Fin n → Bool)) (c : Circuit n) : Prop :=
  c.Valid ∧ c.size ≤ S ∧
    (∀ x, x ∉ L → c.eval x = false) ∧
    p * (T.card : ℝ) ≤
      ((T.filter fun x => c.eval x = true).card : ℝ)

def falseCircuit {n : Nat} : Circuit n :=
  ⟨[Gate.const false], n⟩

def join {n : Nat} : List (Circuit n) → Circuit n
  | [] => falseCircuit
  | [c] => c
  | c :: d :: cs => orMerge c (join (d :: cs))

noncomputable def chooseCover {n : Nat} (L : Finset (Fin n → Bool))
    (S : Nat) (p : ℝ)
    (hcover : ∀ T, T ⊆ L → T.Nonempty →
      ∃ c : Circuit n, CoverSpec L S p T c)
    (T : Finset (Fin n → Bool)) (hsub : T ⊆ L) : Circuit n := by
  classical
  exact if hn : T.Nonempty then Classical.choose (hcover T hsub hn)
    else falseCircuit

noncomputable def residual {n : Nat} (L : Finset (Fin n → Bool))
    (S : Nat) (p : ℝ)
    (hcover : ∀ T, T ⊆ L → T.Nonempty →
      ∃ c : Circuit n, CoverSpec L S p T c) :
    Nat → {T : Finset (Fin n → Bool) // T ⊆ L}
  | 0 => ⟨L, fun _ hx => hx⟩
  | j + 1 =>
      let prev := residual L S p hcover j
      let c := chooseCover L S p hcover prev.val prev.property
      ⟨prev.val.filter (fun x => c.eval x = false), by
        intro x hx
        have hx' : x ∈ prev.val := (Finset.mem_filter.mp hx).1
        exact prev.property hx'⟩

noncomputable def selectedAt {n : Nat} (L : Finset (Fin n → Bool))
    (S : Nat) (p : ℝ)
    (hcover : ∀ T, T ⊆ L → T.Nonempty →
      ∃ c : Circuit n, CoverSpec L S p T c) (j : Nat) : Circuit n :=
  let T := residual L S p hcover j
  chooseCover L S p hcover T.val T.property

end StandardDAG


