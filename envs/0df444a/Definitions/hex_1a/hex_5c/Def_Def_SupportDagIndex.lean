-- Prove2me | Definitions.hex_1a.hex_5c.Def_Def_SupportDagIndex
-- name    : Def_SupportDagIndex
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T13:09:40.84612+00:00
-- url     : https://prove2.me/theorems/1a5c594c-7ee1-5c40-87ca-b5e19000b082
-- title:
--   Binary support-disjoint DAGs and indexed heavy-child search
-- statement:
--   Defines support-union/disjointness, topological numbering and graph reachability; heavy children and correctly indexed power-of-two heavy descendants; descending jump-table search with explicit comparison charges and a finite light-edge budget; and the asserted exact reachability and quantitative cost proposition. The support and numbering accesses are comparison oracles, while jump-table construction and support-set storage are separate.
-- source:
--   Research candidate events P06:389–390; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4; research-archive/math-seats/live/2026-11-30/P06v220261130T030945Z01-P06v220261130T030945Z01.jsonl line 1.

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation

namespace SupportDagIndex

structure Dag (n s : ℕ) where
  left : Fin s → Option (Fin s)
  right : Fin s → Option (Fin s)
  support : Fin s → Finset (Fin n)
  topo : Fin s → ℕ
  topo_injective : Function.Injective topo
  binary : ∀ v, (left v).isSome = (right v).isSome
  left_increases : ∀ v w, left v = some w → topo v < topo w
  right_increases : ∀ v w, right v = some w → topo v < topo w
  child_supports : ∀ v l r, left v = some l → right v = some r →
    support v = support l ∪ support r ∧ Disjoint (support l) (support r)

def child {n s : ℕ} (g : Dag n s) (v w : Fin s) : Prop :=
  g.left v = some w ∨ g.right v = some w

def heavy {n s : ℕ} (g : Dag n s) (v : Fin s) : Option (Fin s) :=
  match g.left v, g.right v with
  | some l, some r => if (g.support l).card ≥ (g.support r).card then some l else some r
  | _, _ => none

def heavyIter {n s : ℕ} (g : Dag n s) : ℕ → Option (Fin s) → Option (Fin s)
  | 0, v => v
  | t + 1, v => (heavyIter g t v).bind (heavy g)

abbrev Levels (s : ℕ) := Nat.log2 (s + 1) + 1

structure JumpTable {n s : ℕ} (g : Dag n s) where
  jump : Fin s → Fin (Levels s) → Option (Fin s)
  correct : ∀ v k, jump v k = heavyIter g (2 ^ k.val) (some v)

def eligible {n s : ℕ} (g : Dag n s) (x : Fin n) (target v : Fin s) : Bool :=
  decide (x ∈ g.support v) && decide (g.topo v ≤ g.topo target)

def scanStep {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target : Fin s) (state : Fin s × ℕ) (k : Fin (Levels s)) : Fin s × ℕ :=
  match j.jump state.1 k with
  | none => state
  | some v => if eligible g x target v then (v, state.2 + 2) else (state.1, state.2 + 2)

def scan {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target v : Fin s) (tests : ℕ) : Fin s × ℕ :=
  ((List.finRange (Levels s)).reverse).foldl (scanStep g j x target) (v, tests)

def nextEligible {n s : ℕ} (g : Dag n s) (x : Fin n) (target v : Fin s) : Option (Fin s) :=
  match g.left v, g.right v with
  | some l, some r => if eligible g x target l then some l else if eligible g x target r then some r else none
  | _, _ => none

def walk {n s : ℕ} (g : Dag n s) (j : JumpTable g) (x : Fin n) (target : Fin s) :
    ℕ → Fin s → ℕ → Bool × ℕ
  | 0, v, tests => (decide (v = target), tests)
  | fuel + 1, v, tests =>
      if v = target then (true, tests) else
      let (w, afterScan) := scan g j x target v tests
      if w = target then (true, afterScan) else
      match nextEligible g x target w with
      | none => (false, afterScan + 4)
      | some u => walk g j x target fuel u (afterScan + 4)

def query {n s : ℕ} (g : Dag n s) (j : JumpTable g) (x : Fin n) (root target : Fin s) : Bool × ℕ :=
  if eligible g x target root then walk g j x target (Nat.log2 (n + 1) + 2) root 2 else (false, 2)

def FullStatement : Prop :=
  ∀ (n s : ℕ) (g : Dag n s) (j : JumpTable g) (root target : Fin s) (x : Fin n),
    x ∈ g.support target →
    ((query g j x root target).1 = true ↔ Relation.ReflTransGen (child g) root target) ∧
    (query g j x root target).2 ≤
      2 + (Nat.log2 (n + 1) + 2) * (2 * Levels s + 4)

end SupportDagIndex


