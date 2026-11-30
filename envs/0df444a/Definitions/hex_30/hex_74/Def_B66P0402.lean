-- Prove2me | Definitions.hex_30.hex_74.Def_B66P0402
-- name    : B66P0402
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:30:18.718324+00:00
-- url     : https://prove2.me/theorems/30745df8-43dd-56e1-9985-e6912f745b17
-- title:
--   Executable bounded-fan-in Boolean circuits and truth table search
-- statement:
--   A gate slot reads an input or previously computed slot; unavailable references return false. The fixed-length word and table encodings are invertible and the chosen table is selected by a finite minimum.
-- source:
--   Formalized research result, inventory entry P04-02.

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Max

namespace SparseCircuitDiagonal

/-- A bounded-fan-in Boolean gate. References name input wires or gate slots. -/
inductive Gate (w : ℕ) where
  | const (b : Bool)
  | wire (i : Fin w)
  | neg (i : Fin w)
  | and (i j : Fin w)
  | or (i j : Fin w)
  deriving DecidableEq

def gateCode (w : ℕ) : Gate w ≃ Bool ⊕ (Fin w ⊕ (Fin w ⊕ ((Fin w × Fin w) ⊕ (Fin w × Fin w)))) where
  toFun := fun
    | .const v => .inl v
    | .wire i => .inr (.inl i)
    | .neg i => .inr (.inr (.inl i))
    | .and i j => .inr (.inr (.inr (.inl (i,j))))
    | .or i j => .inr (.inr (.inr (.inr (i,j))))
  invFun := fun
    | .inl v => .const v
    | .inr (.inl i) => .wire i
    | .inr (.inr (.inl i)) => .neg i
    | .inr (.inr (.inr (.inl (i,j)))) => .and i j
    | .inr (.inr (.inr (.inr (i,j)))) => .or i j
  left_inv := by intro g; cases g <;> rfl
  right_inv := by rintro (b|i|i|⟨i,j⟩|⟨i,j⟩) <;> rfl
instance (w : ℕ) : Fintype (Gate w) := Fintype.ofEquiv _ (gateCode w).symm

/-- A size-`s` circuit description: exactly `s` gate slots and one output wire.
    A reference to a not-yet-computed slot evaluates to false; replacing such
    references by constants gives an ordinary acyclic fan-in-two circuit. -/
abbrev CircuitCode (n s : ℕ) := (Fin s → Gate (n + s)) × Fin (n + s)

/-- An n-bit input is represented by its bit vector. -/
abbrev Input (n : ℕ) := Fin n → Bool

/-- A language slice at length n, represented by its truth table. -/
abbrev Table (n : ℕ) := Input n → Bool

/-- Read a wire from the original inputs followed by the already computed gates. -/
def readWire {n s : ℕ} (x : Input n) (values : List Bool) (i : Fin (n + s)) : Bool :=
  (List.ofFn x ++ values).getD i.val false

/-- Evaluate one fan-in-at-most-two gate against the wires already available. -/
def evalGate {n s : ℕ} (x : Input n) (values : List Bool) : Gate (n + s) → Bool
  | .const b => b
  | .wire i => readWire x values i
  | .neg i => !(readWire x values i)
  | .and i j => readWire x values i && readWire x values j
  | .or i j => readWire x values i || readWire x values j

/-- Sequential circuit evaluation; forward references denote false constants. -/
def runGates {n s : ℕ} (x : Input n) (gates : Fin s → Gate (n + s)) : List Bool :=
  (List.ofFn gates).foldl (fun prior gate => prior ++ [evalGate x prior gate]) []
/-- The output bit of a concrete bounded-fan-in circuit encoding. -/
def evalCircuit {n s : ℕ} (code : CircuitCode n s) (x : Input n) : Bool :=
  (List.ofFn x ++ runGates x code.1).getD code.2.val false

/-- The table computed by an encoded circuit. -/
def circuitTable {n s : ℕ} (code : CircuitCode n s) : Table n :=
  fun x => evalCircuit code x

/-- The finite family of all gate encodings of a fixed size. -/
abbrev CircuitFamily (n s : ℕ) := CircuitCode n s

/-- The number of positive inputs selected at length n. -/
def supportSize (n : ℕ) : ℕ := 2 ^ n.log2 ^ 2

/-- A coarse bound on fixed-size circuit descriptions. -/
def smallCircuitCountBound (n s : ℕ) : ℕ :=
  (2 + 2 * (n + s) + 2 * (n + s) ^ 2) ^ s * (n + s)

/-- All circuit descriptions with at most `b` gate slots. -/
abbrev CodeUpTo (n b : ℕ) := Σ s : Fin (b + 1), CircuitCode n s.val

/-- Truth table of a bounded-fan-in circuit code, viewed on n-bit words. -/
def codeTable {n b : ℕ} (c : CodeUpTo n b) : Table n :=
  circuitTable c.2

/-- The support of a Boolean truth table. -/
def tableSupport {n : ℕ} (t : Table n) : Finset (Input n) :=
  Finset.univ.filter (fun x => t x=true)

/-- Every table represented by a circuit with at most `b` gates. -/
def represented (n b : ℕ) : Finset (Table n) :=
  Finset.univ.image (codeTable (n := n) (b := b))

/-- A computable, invertible indexing of all binary words. -/
def wordCode : (n : ℕ) → Fin (2^n) ≃ Input n
  | 0 => ⟨fun _ _ => false, fun _ => 0, fun x => Fin.ext (by have h := x.isLt; change x.val<1 at h; change 0=x.val; omega), fun _ => Subsingleton.elim _ _⟩
  | n+1 => (finCongr (pow_succ 2 n)).trans
      (finProdFinEquiv.symm.trans (((wordCode n).prodCongr finTwoEquiv).trans
        ((Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Bool)))))

def tableCode (n : ℕ) : Fin (2^(2^n)) ≃ Table n :=
  (wordCode (2^n)).trans ((wordCode n).arrowCongr (Equiv.refl _))

/-- All admissible table codes, in a computable finite ordered domain. -/
def candidates (n b : ℕ) : Finset (Fin (2^(2^n))) :=
  Finset.univ.filter fun t =>
    (tableSupport (tableCode n t)).card = supportSize n ∧ tableCode n t ∉ represented n b

/-- Select the least admissible code; on a length with no such code, return empty. -/
def chosenTable (n b : ℕ) : Table n :=
  if h : (candidates n b).Nonempty then tableCode n ((candidates n b).min' h) else fun _ => false

def gateThreshold (n : ℕ) : ℕ := 2 ^ (n.log2^2/2)

/-- A binary string is read as an n-bit input, padding missing positions by 0. -/
def inputOfWord (n : ℕ) (x : List Bool) : Input n :=
  fun i => x.getD i.val false

/-- The language generated by the diagonal truth tables. -/
def language (x : List Bool) : Bool :=
  chosenTable x.length (gateThreshold x.length) (inputOfWord x.length x)

theorem chosenTable_spec (n b : ℕ)
    (h : (candidates n b).Nonempty) :
    (tableSupport (chosenTable n b)).card = supportSize n ∧
      chosenTable n b ∉ represented n b := by
  rw [chosenTable,dif_pos h]
  exact (Finset.mem_filter.mp (Finset.min'_mem (candidates n b) h)).2


end SparseCircuitDiagonal


