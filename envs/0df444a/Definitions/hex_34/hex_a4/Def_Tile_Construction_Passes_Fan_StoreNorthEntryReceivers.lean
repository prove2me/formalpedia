-- Prove2me | Definitions.hex_34.hex_a4.Def_Tile_Construction_Passes_Fan_StoreNorthEntryReceivers
-- name    : Tile_Construction_Passes_Fan_StoreNorthEntryReceivers
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:04:35.859372+00:00
-- url     : https://prove2.me/theorems/34a4739a-1822-4f93-8868-a38a5ef00d52
-- title:
--   Tile.Construction.Passes.Fan.StoreNorthEntryReceivers
-- statement:
--   The first northbound store edge. The run always has at least twelve.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.StoreNorthEntryReceivers` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/StoreNorthEntryReceivers.lean

import Definitions.hex_69.hex_87.Def_Tile_Construction_Passes_Fan_Station
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreNorthEntryReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

/-- The four source north-run lengths are positive. -/
theorem count_pos (b w : Bool) : 0 < northRunCount b w := by
  cases b <;> cases w <;> decide

/-- Index zero in the source north-run range. -/
def firstIndex (s : State) (b : Bool) : Fin (northRunCount b (output s b).1) :=
  ⟨0,count_pos b (output s b).1⟩

/-- The exact source first north-run move. -/
def firstMove (p : Parity) (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  (pos (storeX p) (sourceStartY b + 1) 2,northRunTile p s b (firstIndex s b))

end Tile.Construction.Passes.Fan.StoreNorthEntryReceivers


