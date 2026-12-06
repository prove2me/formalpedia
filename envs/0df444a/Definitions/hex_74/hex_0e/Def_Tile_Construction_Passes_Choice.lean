-- Prove2me | Definitions.hex_74.hex_0e.Def_Tile_Construction_Passes_Choice
-- name    : Tile_Construction_Passes_Choice
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:37:19.970404+00:00
-- url     : https://prove2.me/theorems/740e62b5-ae1a-41b3-8712-d9b0184c9d14
-- title:
--   Tile.Construction.Passes.Choice
-- statement:
--   The generic R1 pass with declared choices.
--
--   Definition layer of module `Tile.Construction.Passes.Choice` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Choice.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_43.hex_d2.Def_Tile_Checker_FiniteSingletonRouteTranslation
import Definitions.hex_fa.hex_37.Def_Tile_ATAM_Frontier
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

namespace Tile.Construction.Passes.Choice

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A route entry: a move and an optional declared alternative tile placed at
the same cell. -/
abbrev Entry (d : ℕ) (Label : Type*) :=
  PhysicalMove d Label × Option (PhysicalTile d Label)

/-- The tiles offered at an entry's cell: the move's tile, and the declared
alternative if any. -/
def Entry.tiles (e : Entry d Label) : Finset (PhysicalTile d Label) :=
  match e.2 with
  | none => {e.1.2}
  | some t => {e.1.2, t}

/-- Translate an entry (the alternative tile is at the translated cell too). -/
def translateEntry (v : Position d) (e : Entry d Label) : Entry d Label :=
  (translateMove v e.1, e.2)

/-- `LocalStepOK` with a declared alternative: the out face of `current` is
received exactly by the tiles of `next` (one, or the move and its declared
alternative), and every other face of `current` looks at an occupied cell or
has no receiver. -/
structure LocalStepC (S : System d Label) (index : PortIndex d Label)
    (occupied : Finset (Position d)) (current : PhysicalMove d Label)
    (out : Direction d) (next : Entry d Label) : Prop where
  position : nbr current.1 out = next.1.1
  fresh : next.1.1 ∉ occupied
  receivers : indexedIncoming S index current.2 out = next.tiles
  other : ∀ e, e ≠ out →
    nbr current.1 e ∈ occupied ∨ indexedIncoming S index current.2 e = ∅

/-- A route of entries whose every consecutive step is a checked local step;
the occupied set grows by the cells already placed. -/
def RouteOKC (S : System d Label) (index : PortIndex d Label) :
    Finset (Position d) → List (Entry d Label) → Prop
  | _, [] => True
  | _, [_] => True
  | occupied, current :: next :: rest =>
      (∃ out, LocalStepC S index occupied current.1 out next) ∧
        RouteOKC S index (insert current.1.1 occupied) (next :: rest)

/-- Receiver exactness of an index at one producer tile: its lookups are the
real receiver sets of the system in every direction. -/
def ExactAt (S : System d Label) (index : PortIndex d Label)
    (u : PhysicalTile d Label) : Prop :=
  ∀ out, indexedIncoming S index u out = incomingTiles S u out

namespace DeclRun

variable {S : System d Label}

end DeclRun

/-- The finite data of one pass type with declared choices: a driver
automaton over a symbol type and, for every automaton state and symbol, one
zero-origin station template of entries (moves with optional declared
alternatives) with its launch, exit and blocker cells.  Stations are
right-anchored as in `Tile.Construction.Passes.Driver.Driver`: the station with `k` symbols still to
read after it sits at `origin k = k • shift`. -/
structure Driver (d : ℕ) (Label : Type*) where
  /-- The control states of the driver automaton. -/
  State : Type
  /-- The symbols read, one per station (for SELECT: a bit and a choice). -/
  Sym : Type
  /-- The transition read at a station. -/
  step : State → Sym → State
  /-- The displacement from a station to the previous station of the row. -/
  shift : Position d
  /-- The zero-origin entries of the station entered in a state reading a symbol. -/
  template : State → Sym → List (Entry d Label)
  /-- The first move of the template: the launch cell the previous station exposes. -/
  first : State → Sym → PhysicalMove d Label
  /-- The move checked after the route but not placed: the next station's
  launch (`false`) or the declared handoff of the pass (`true`). -/
  exit : State → Sym → Bool → PhysicalMove d Label
  /-- Blockers present from the start of the pass (read guards, exit guards). -/
  carried : State → Sym → Bool → Finset (Position d)
  /-- Blockers written by the previous station (or supplied by the entry). -/
  parent : State → Sym → Bool → Finset (Position d)
  /-- Which `(state, symbol)` pairs may be the last station of a row. -/
  live : State → Sym → Bool

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

/-- The origin of the station with `k` symbols still to read after it. -/
def origin : ℕ → Position d
  | 0 => 0
  | k + 1 => Position.translate D.shift (origin k)

/-- The entries of a station placed at the origin of the station with `k`
symbols still to read. -/
def placed (s : D.State) (σ : D.Sym) (k : ℕ) : List (Entry d Label) :=
  (D.template s σ).map (translateEntry (D.origin k))

/-- The entries of a whole row read from state `s`. -/
def passSchedule : D.State → List D.Sym → List (Entry d Label)
  | _, [] => []
  | s, σ :: w => D.placed s σ w.length ++ passSchedule (D.step s σ) w

/-- The stations of a row: state entered, symbol read, remaining suffix. -/
def stations : D.State → List D.Sym → List (D.State × D.Sym × List D.Sym)
  | _, [] => []
  | s, σ :: w => (s, σ, w) :: stations (D.step s σ) w

/-- **The finite obligations of a driver with declared choices**, all on the
zero-origin templates.  `route` is `RouteOKC` of `template ++ [exit]`; `exact`
asks the index to give the real receivers at the template tiles (it follows
from a whole-inventory `checkB`, `exactAt_of_checkB`). -/
structure Obligations (S : System d Label) (index : PortIndex d Label) : Prop where
  head_first : ∀ s σ, (D.template s σ).head? = some (D.first s σ, none)
  nodup : ∀ s σ final, (final = true → D.live s σ = true) →
    (((D.template s σ).map fun e => e.1.1) ++ [(D.exit s σ final).1]).Nodup
  route : ∀ s σ final, (final = true → D.live s σ = true) →
    RouteOKC S index (D.carried s σ final ∪ D.parent s σ final)
      (D.template s σ ++ [(D.exit s σ final, none)])
  exit_nonfinal : ∀ s σ σ', D.first (D.step s σ) σ' = translateMove D.shift (D.exit s σ false)
  parent_produced : ∀ s σ σ' final, ∀ p ∈ D.parent (D.step s σ) σ' final,
    ∃ q ∈ D.template s σ, p = Position.translate D.shift q.1.1
  separated : ∀ j, 1 ≤ j → ∀ s σ s' σ', ∀ q ∈ D.template s σ, ∀ q' ∈ D.template s' σ',
    Position.translate (D.origin j) q.1.1 ≠ q'.1.1
  exit_separated : ∀ j, 1 ≤ j → ∀ s σ s' σ', D.live s' σ' = true →
    ∀ q ∈ D.template s σ, Position.translate (D.origin j) q.1.1 ≠ (D.exit s' σ' true).1
  exact : ∀ s σ, ∀ q ∈ D.template s σ, ExactAt S index q.1.2

/-- Per-entry bounds along one axis from which both separation obligations
follow. -/
structure Extent where
  axis : Fin d
  lo : ℤ
  hi : ℤ
  Lo : Position d → Prop
  Hi : Position d → Prop
  lo_lt_hi : lo < hi
  shift_axis : D.shift axis = lo - hi
  extent : ∀ s σ, ∀ q ∈ D.template s σ, lo ≤ q.1.1 axis ∧ q.1.1 axis ≤ hi
  lo_face : ∀ s σ, ∀ q ∈ D.template s σ, q.1.1 axis = lo → Lo q.1.1
  hi_face : ∀ s σ, ∀ q ∈ D.template s σ, q.1.1 axis = hi → Hi q.1.1
  faces_apart : ∀ p, Hi p → ¬ Lo (Position.translate D.shift p)
  exit_extent : ∀ s σ, D.live s σ = true →
    lo ≤ (D.exit s σ true).1 axis ∧ (D.exit s σ true).1 axis ≤ hi
  exit_lo : ∀ s σ, D.live s σ = true → (D.exit s σ true).1 axis = lo → Lo (D.exit s σ true).1

end Driver

end Tile.Construction.Passes.Choice


