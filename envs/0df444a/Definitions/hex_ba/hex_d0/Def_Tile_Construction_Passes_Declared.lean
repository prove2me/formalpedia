-- Prove2me | Definitions.hex_ba.hex_d0.Def_Tile_Construction_Passes_Declared
-- name    : Tile_Construction_Passes_Declared
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:49:55.250808+00:00
-- url     : https://prove2.me/theorems/bad035ae-3cfd-4115-a52b-ffc3f196474e
-- title:
--   Tile.Construction.Passes.Declared
-- statement:
--   The pass drivers as declared passes.
--
--   Definition layer of module `Tile.Construction.Passes.Declared` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Declared.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_e6.hex_b3.Def_Tile_Construction_Passes_Driver
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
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

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace Tile.Construction.Passes.Declared

/-- The union of a family of finite sets indexed by a list. -/
def listUnion {α β : Type*} [DecidableEq β] (l : List α) (f : α → Finset β) : Finset β :=
  l.foldr (fun a s => f a ∪ s) ∅

end Tile.Construction.Passes.Declared

open Tile.Construction.Passes.Declared

namespace Tile.Construction.Passes.Driver.Driver

variable {d : ℕ} {Label : Type*} [DecidableEq Label] (D : Driver d Label)

/-- The cells a `PassCut` needs occupied: the carried blockers of every
remaining station and the parent blockers of the current station. -/
def cutOccupied (s : D.State) (b : Bool) (w : List Bool) : Finset (Position d) :=
  listUnion (D.stations s (b :: w)) (fun t =>
      (D.carried t.1 t.2.1 t.2.2.isEmpty).image (Position.translate (D.origin t.2.2.length))) ∪
    (D.parent s b w.isEmpty).image (Position.translate (D.origin w.length))

/-- The cells a `PassCut` needs vacant: every remaining route cell and the
final handoff cell. -/
def cutVacant (s : D.State) (b : Bool) (w : List Bool) : Finset (Position d) :=
  listUnion (D.stations s (b :: w)) (fun t =>
      ((D.placed t.1 t.2.1 t.2.2.length).map Prod.fst).toFinset) ∪
    {(D.finalExit s b w).1}

/-- The cells a row writes. -/
def passCells (S : System d Label) (s : D.State) (b : Bool) (w : List Bool) :
    Finset (Position d) :=
  ((D.passSchedule S s (b :: w)).map (·.position)).toFinset

end Tile.Construction.Passes.Driver.Driver

namespace Tile.Construction.Passes.Choice

variable {d : ℕ} {Label : Type} [DecidableEq Label]

section DeclRunPass

variable {S : System d Label}

end DeclRunPass

end Tile.Construction.Passes.Choice


