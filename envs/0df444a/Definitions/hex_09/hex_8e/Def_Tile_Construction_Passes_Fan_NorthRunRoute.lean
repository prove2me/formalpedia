-- Prove2me | Definitions.hex_09.hex_8e.Def_Tile_Construction_Passes_Fan_NorthRunRoute
-- name    : Tile_Construction_Passes_Fan_NorthRunRoute
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:07:50.762486+00:00
-- url     : https://prove2.me/theorems/098e6e0f-feda-4285-b048-ec0e94fc4416
-- title:
--   Tile.Construction.Passes.Fan.NorthRunRoute
-- statement:
--   Structural induction over native north-run prefixes. The route stops at.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.NorthRunRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/NorthRunRoute.lean

import Definitions.hex_27.hex_96.Def_Tile_Construction_Passes_Fan_NorthRunReceivers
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

namespace Tile.Construction.Passes.Fan.NorthRunRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.NorthRunReceivers

/-- Natural-index form of the source row grammar, used only below the run
length in route statements. It agrees with nativeRunMove on valid indices. -/
def move (p : Parity) (s : State) (b : Bool) (i : Nat) : Position 3 × PhysicalTile 3 Label :=
  (runPos p b i, changedStoreTile p s b (runPos p b i)
    (tile2 ym (.north (.northPath (transition p s b) i))
      yp (.north (.northPath (transition p s b) (i+1)))))

/-- Occupied predecessor corner and earlier source run rows. -/
def occupied (p : Parity) (b : Bool) (k : Nat) : Finset (Position 3) :=
  insert (pos (storeX p) (sourceStartY b) 2) ((Finset.range k).image (runPos p b))

end Tile.Construction.Passes.Fan.NorthRunRoute


