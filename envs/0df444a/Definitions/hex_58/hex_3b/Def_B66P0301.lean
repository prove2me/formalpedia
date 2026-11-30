-- Prove2me | Definitions.hex_58.hex_3b.Def_B66P0301
-- name    : B66P0301
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:28:18.390286+00:00
-- url     : https://prove2.me/theorems/583ba51f-d962-53de-b1bb-b556c8b711ae
-- title:
--   Adaptive trees of simultaneous binary-prefix tests
-- statement:
--   Each tree node chooses a batch of literal binary strings. All prefix-answers are returned together. The next node is a function of the entire Boolean answer vector. A leaf returns a binary string.
-- source:
--   Formalized research result, inventory entry P03-01.

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PrefixBlackBox

/-- One node runs a simultaneous family of actual binary-prefix tests. The next
node may depend on their entire yes/no vector. Only the per-round budgets are fixed. -/
inductive Tree : List Nat → Type where
  | leaf (value : List Bool) : Tree []
  | ask {q : Nat} {qs : List Nat} (tests : Fin q → List Bool)
      (next : (Fin q → Bool) → Tree qs) : Tree (q::qs)

def answers {q : Nat} (tests : Fin q → List Bool) (target : List Bool) : Fin q → Bool :=
  fun j => decide (tests j <+: target)

def run {qs : List Nat} (t : Tree qs) (target : List Bool) : List Bool :=
  match t with
  | .leaf v => v
  | .ask f next => run (next (answers f target)) target

def recovers {qs : List Nat} (t : Tree qs) (m : Nat) : Prop :=
  ∀ target : List Bool, target.length=m → run t target=target

def capacity (qs : List Nat) := (qs.map (·+1)).prod

end PrefixBlackBox


