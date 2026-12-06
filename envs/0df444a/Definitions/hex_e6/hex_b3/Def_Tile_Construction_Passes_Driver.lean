-- Prove2me | Definitions.hex_e6.hex_b3.Def_Tile_Construction_Passes_Driver
-- name    : Tile_Construction_Passes_Driver
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:38:19.659019+00:00
-- url     : https://prove2.me/theorems/e6b31d6e-fd06-4461-b2ad-41e910f5acff
-- title:
--   Tile.Construction.Passes.Driver
-- statement:
--   The generic R1 pass: a driver automaton over a row of stations.
--
--   Definition layer of module `Tile.Construction.Passes.Driver` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Driver.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_43.hex_d2.Def_Tile_Checker_FiniteSingletonRouteTranslation
import Definitions.hex_d5.hex_05.Def_Tile_Checker_FiniteSingletonRoute
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The finite data of one pass type: a driver automaton over the input
symbols and, for every automaton state and symbol, one zero-origin station
template with its launch, exit and blocker cells.  Stations are
right-anchored: the station with `k` symbols still to read after it sits at
`origin k = k • shift`, the last station at the lattice origin. -/
structure Driver (d : ℕ) (Label : Type*) where
  /-- The control states of the driver automaton. -/
  State : Type
  /-- The transition read at a station: state entered, symbol read, state left in. -/
  step : State → Bool → State
  /-- The displacement from a station to the previous station of the row
  (the one that reads the earlier symbol). -/
  shift : Position d
  /-- The zero-origin route of the station entered in a state reading a symbol. -/
  template : State → Bool → List (PhysicalMove d Label)
  /-- The first move of the template: the launch cell the previous station exposes. -/
  first : State → Bool → PhysicalMove d Label
  /-- The move checked after the route but not placed: for `final = false` the
  next station's launch, for `final = true` the declared handoff of the pass. -/
  exit : State → Bool → Bool → PhysicalMove d Label
  /-- Blockers the route reads that are present from the start of the pass
  (read guards, exit guards), by state, symbol and finality. -/
  carried : State → Bool → Bool → Finset (Position d)
  /-- Blockers the route reads that the previous station writes (or, for the
  first station, the entry supplies). -/
  parent : State → Bool → Bool → Finset (Position d)
  /-- Which `(state, symbol)` pairs may be the last station of a row: only
  these have a certified handoff exit. -/
  live : State → Bool → Bool

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

/-- The origin of the station with `k` symbols still to read after it. -/
def origin : ℕ → Position d
  | 0 => 0
  | k + 1 => Position.translate D.shift (origin k)

@[simp] theorem origin_zero : D.origin 0 = 0 := rfl

theorem origin_succ (k : ℕ) :
    D.origin (k + 1) = Position.translate D.shift (D.origin k) := rfl

/-- Along any axis the origin of station `k` is `k` times the shift. -/
theorem origin_apply (k : ℕ) (a : Fin d) : D.origin k a = (k : ℤ) * D.shift a := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [origin_succ, Position.translate_apply, ih]
      push_cast
      ring

/-- The template of a station placed at the origin of the station with `k`
symbols still to read. -/
def placed (s : D.State) (b : Bool) (k : ℕ) : List (PhysicalMove d Label) :=
  (D.template s b).map (translateMove (D.origin k))

/-- The placements of one station as placements of a system. -/
def stationSchedule (S : System d Label) (s : D.State) (b : Bool) (k : ℕ) :
    List S.Placement :=
  (D.placed s b k).map (Move.toPlacement S)

/-- The placements of a whole row read from state `s`: one station per
symbol, each entered in the state the previous one left. -/
def passSchedule (S : System d Label) : D.State → List Bool → List S.Placement
  | _, [] => []
  | s, b :: w => D.stationSchedule S s b w.length ++ passSchedule S (D.step s b) w

theorem passSchedule_cons (S : System d Label) (s : D.State) (b : Bool) (w : List Bool) :
    D.passSchedule S s (b :: w) =
      D.stationSchedule S s b w.length ++ D.passSchedule S (D.step s b) w := rfl

/-- The stations of a row: state entered, symbol read, remaining suffix. -/
def stations : D.State → List Bool → List (D.State × Bool × List Bool)
  | _, [] => []
  | s, b :: w => (s, b, w) :: stations (D.step s b) w

/-- The last station of a row: the state it is entered in and its symbol. -/
def lastStation : D.State → Bool → List Bool → D.State × Bool
  | s, b, [] => (s, b)
  | s, b, b' :: w => lastStation (D.step s b) b' w

/-- The declared handoff of a row: the final exit of its last station, at
the lattice origin. -/
def finalExit (s : D.State) (b : Bool) (w : List Bool) : PhysicalMove d Label :=
  D.exit (D.lastStation s b w).1 (D.lastStation s b w).2 true

/-- **The finite obligations of a driver**, all on the zero-origin
templates.  `route` is the whole-inventory receiver check of
`Tile.Checker.FiniteSingletonRoute` (discharged by `fastRouteCheck_sound`
from a kernel-evaluated table check); the others are equalities and
membership facts on the finite tables.  `separated` and `exit_separated`
quantify over all pitches `j ≥ 1`; `Extent.separated` and
`Extent.exit_separated` derive them from per-entry bounds. -/
structure Obligations (S : System d Label) (index : PortIndex d Label) : Prop where
  head_first : ∀ s b, (D.template s b).head? = some (D.first s b)
  nodup : ∀ s b final, (final = true → D.live s b = true) →
    ((D.template s b ++ [D.exit s b final]).map Prod.fst).Nodup
  route : ∀ s b final, (final = true → D.live s b = true) →
    RouteOK S index (D.carried s b final ∪ D.parent s b final)
      (D.template s b ++ [D.exit s b final])
  exit_nonfinal : ∀ s b b', D.first (D.step s b) b' = translateMove D.shift (D.exit s b false)
  parent_produced : ∀ s b b' final, ∀ p ∈ D.parent (D.step s b) b' final,
    ∃ q ∈ D.template s b, p = Position.translate D.shift q.1
  separated : ∀ j, 1 ≤ j → ∀ s b s' b', ∀ q ∈ D.template s b, ∀ q' ∈ D.template s' b',
    Position.translate (D.origin j) q.1 ≠ q'.1
  exit_separated : ∀ j, 1 ≤ j → ∀ s b s' b', D.live s' b' = true →
    ∀ q ∈ D.template s b, Position.translate (D.origin j) q.1 ≠ (D.exit s' b' true).1

/-- Per-entry bounds along one axis from which both separation obligations
follow.  Every field is a finite check on the zero-origin tables. -/
structure Extent where
  axis : Fin d
  lo : ℤ
  hi : ℤ
  Lo : Position d → Prop
  Hi : Position d → Prop
  lo_lt_hi : lo < hi
  shift_axis : D.shift axis = lo - hi
  extent : ∀ s b, ∀ q ∈ D.template s b, lo ≤ q.1 axis ∧ q.1 axis ≤ hi
  lo_face : ∀ s b, ∀ q ∈ D.template s b, q.1 axis = lo → Lo q.1
  hi_face : ∀ s b, ∀ q ∈ D.template s b, q.1 axis = hi → Hi q.1
  faces_apart : ∀ p, Hi p → ¬ Lo (Position.translate D.shift p)
  exit_extent : ∀ s b, D.live s b = true →
    lo ≤ (D.exit s b true).1 axis ∧ (D.exit s b true).1 axis ≤ hi
  exit_lo : ∀ s b, D.live s b = true → (D.exit s b true).1 axis = lo → Lo (D.exit s b true).1

end Driver

end Tile.Construction.Passes.Driver


