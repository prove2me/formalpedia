-- Prove2me | Definitions.hex_b5.hex_87.Def_B66P0401
-- name    : B66P0401
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:40:00.994374+00:00
-- url     : https://prove2.me/theorems/b58771e7-b4d7-5a1e-a05d-fb52467c8528
-- title:
--   Bounded-fan-in circuit descriptions and sparse support scale
-- statement:
--   An ordered gate list with constants, wires, negation, and binary AND/OR, evaluated using only previous gates. SparseScale measures the integer version of m + mK/log₂(m+K).
-- source:
--   Formalized research result, inventory entry P04-01.

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring

namespace SparseSupportCircuit

/-- A bit-vector input. -/
abbrev Input (m : ℕ) := Fin m → Bool

/-- Fan-in-at-most-two gates; constants and wires cost no operation in the usual
encoding, but occupy a slot here just as in the pinned P04 circuit model. -/
inductive Gate (w : ℕ) where
  | const (b : Bool)
  | wire (i : Fin w)
  | neg (i : Fin w)
  | and (i j : Fin w)
  | or (i j : Fin w)
  deriving DecidableEq, Fintype

/-- A size-`s` acyclic circuit description. Gate references are in the combined
input/gate wire space; references to later gates are interpreted as false,
which is equivalent to replacing forward references by constant-zero wires. -/
abbrev CircuitCode (m s : ℕ) := (Fin s → Gate (m + s)) × Fin (m + s)

/-- Read a wire from inputs followed by the already evaluated gates. -/
def readWire {m s : ℕ} (x : Input m) (values : List Bool) (i : Fin (m + s)) : Bool :=
  (List.ofFn x ++ values).getD i.val false

def evalGate {m s : ℕ} (x : Input m) (values : List Bool) : Gate (m + s) → Bool
  | .const b => b
  | .wire i => readWire x values i
  | .neg i => !(readWire x values i)
  | .and i j => readWire x values i && readWire x values j
  | .or i j => readWire x values i || readWire x values j

/-- Sequential evaluation realizes genuine DAG sharing: each gate slot is
computed once and later gates may refer to it. -/
def runGates {m s : ℕ} (x : Input m) (gates : Fin s → Gate (m + s)) : List Bool :=
  (List.ofFn gates).foldl (fun prior gate => prior ++ [evalGate x prior gate]) []

def evalCircuit {m s : ℕ} (code : CircuitCode m s) (x : Input m) : Bool :=
  (List.ofFn x ++ runGates x code.1).getD code.2.val false

/-- The acceptance set of a circuit, represented extensionally. -/
def accepted {m s : ℕ} (code : CircuitCode m s) : Finset (Input m) :=
  Finset.univ.filter fun x => evalCircuit code x

/-- A truth table and its accepting support. -/
abbrev Table (m : ℕ) := Input m → Bool

def support {m : ℕ} (f : Table m) : Finset (Input m) :=
  Finset.univ.filter fun x => f x

/-- Set of all descriptions using exactly `s` gate slots. -/
abbrev CircuitFamily (m s : ℕ) := CircuitCode m s

/-- A coarse description-count bound. -/
def descriptionBound (m s : ℕ) : ℕ :=
  (2 + 2 * (m + s) + 2 * (m + s) ^ 2) ^ s * (m + s)

/-- The scale in the P04-01 claim, with ceiling logarithm expressed by `log2+1`
so the expression is defined uniformly even at small parameters. -/
def sparseScale (m K : ℕ) : ℕ :=
  m + (m * K) / ((m + K).log2 + 1)

end SparseSupportCircuit


