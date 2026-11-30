-- Prove2me | Definitions.hex_db.hex_ca.Def_Def_GroupOrderMinimaxSubsetDP
-- name    : Def_GroupOrderMinimaxSubsetDP
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:48:20.244873+00:00
-- url     : https://prove2.me/theorems/dbcadc9e-ec3a-513a-9db3-563b36a5be4f
-- title:
--   Executable subset-table minimax recurrence and predecessor backtracking
-- statement:
--   Def.lean represents internal and between-group costs for finite group sets, implements a bitmask-indexed subset table in increasing mask order, scans each present last group, accumulates the actual number of evaluated transitions, and reconstructs the selected full order from stored predecessors. The open claim says the returned order is a permutation and its peak equals the table entry and is no greater than that of any other permutation, with transition count at most g·2^g. The cost oracle stands for explicit externally supplied cut evaluations; it is not assumed to calculate rank for free. No proof is supplied.
-- source:
--   Imported P-vs-NP progress/linear-circuits.md 2026-11-22 15:05; fixed GitLab commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7; original Slack report inaccessible during this submission.

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Fin

open Classical

namespace GroupOrderMinimaxSubsetDP
noncomputable section

/-- Appending a whole group incurs the maximum of its internal-cut and
new between-group-cut costs. Both are specified for each already-placed set. -/
structure Costs (g : Nat) where
  internal : Finset (Fin g) → Fin g → Nat
  between : Finset (Fin g) → Nat

def stepCost {g : Nat} (C : Costs g) (S : Finset (Fin g)) (i : Fin g) : Nat :=
  max (C.internal S i) (C.between (insert i S))

def maskSet (g mask : Nat) : Finset (Fin g) :=
  Finset.univ.filter (fun i => mask.testBit i.val)

structure Cell (g : Nat) where
  peak : Nat
  last : Option (Fin g)

def emptyCell (g : Nat) : Cell g := ⟨0, none⟩

/-- Process one mask by considering exactly the present groups as its last
one. `count` is incremented once for each evaluated transition. -/
def fillMask {g : Nat} (C : Costs g) (mask : Nat) (table : Array (Cell g)) :
    Cell g × Nat :=
  let (best, count) := (List.range g).foldl (fun state j =>
    if hj : j < g then
      if mask.testBit j then
        let i : Fin g := ⟨j, hj⟩
        let previous := mask - 2 ^ j
        let candidate := max ((table[previous]?).getD (emptyCell g)).peak
          (stepCost C (maskSet g previous) i)
        let best' := match state.1 with
          | none => some (candidate, i)
          | some (p, old) => if candidate < p then some (candidate, i) else some (p, old)
        (best', state.2 + 1)
      else state
    else state) (none, 0)
  match best with
  | none => (emptyCell g, count)
  | some (p, i) => (⟨p, some i⟩, count)

/-- Masks are processed in ascending order, so every immediate predecessor
is already stored. The table has one entry for each subset. -/
def runDP {g : Nat} (C : Costs g) : Array (Cell g) × Nat :=
  (List.range (2 ^ g - 1)).foldl (fun state k =>
    let mask := k + 1
    let (cell, count) := fillMask C mask state.1
    (state.1.set! mask cell, state.2 + count))
    (Array.replicate (2 ^ g) (emptyCell g), 0)

def reconstruct {g : Nat} (table : Array (Cell g)) : Nat → Nat → List (Fin g)
  | 0, _ => []
  | fuel + 1, mask =>
    match ((table[mask]?).getD (emptyCell g)).last with
    | none => []
    | some i => reconstruct table fuel (mask - 2 ^ i.val) ++ [i]

def orderState {g : Nat} (C : Costs g) (order : List (Fin g)) : Finset (Fin g) × Nat :=
  order.foldl (fun state i => (insert i state.1, max state.2 (stepCost C state.1 i))) (∅, 0)

def ValidOrder {g : Nat} (order : List (Fin g)) : Prop :=
  order.Nodup ∧ order.toFinset = Finset.univ

/-- Open target: the actual subset table and predecessor backtracking return
an optimal group order, using at most g·2^g evaluated transitions. Costs of
obtaining individual cut values, including matrix ranks, are separate. -/
def FullClaim : Prop :=
  ∀ (g : Nat) (C : Costs g),
    let result := runDP C
    let order := reconstruct result.1 g (2 ^ g - 1)
    let peak := ((result.1[2 ^ g - 1]?).getD (emptyCell g)).peak
    ValidOrder order ∧
    (orderState C order).2 = peak ∧
    (∀ other, ValidOrder other → peak ≤ (orderState C other).2) ∧
    result.2 ≤ g * 2 ^ g

end
end GroupOrderMinimaxSubsetDP


