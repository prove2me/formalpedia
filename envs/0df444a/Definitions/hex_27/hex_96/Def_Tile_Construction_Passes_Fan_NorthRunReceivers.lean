-- Prove2me | Definitions.hex_27.hex_96.Def_Tile_Construction_Passes_Fan_NorthRunReceivers
-- name    : Tile_Construction_Passes_Fan_NorthRunReceivers
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:04:23.704566+00:00
-- url     : https://prove2.me/theorems/27969b46-c0d5-4851-9f47-78713450eaf8
-- title:
--   Tile.Construction.Passes.Fan.NorthRunReceivers
-- statement:
--   Interior north-run receivers retain the actual native patch at the last.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.NorthRunReceivers` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/NorthRunReceivers.lean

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

namespace Tile.Construction.Passes.Fan.NorthRunReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

/-- Coordinates for a source north-run row; the natural index starts at zero. -/
def runPos (p : Parity) (b : Bool) (i : Nat) : Position 3 :=
  pos (storeX p) (sourceStartY b + 1 + (i : Int)) 2

/-- The source north-run move before the native outgoing-port patch. -/
def rawRunMove (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) : Position 3 × PhysicalTile 3 Label :=
  (runPos p b i.val,northRunTile p s b i)

/-- The actual native row. Its position lies below the north17 insertion;
the last row retains the bridge label on its outgoing face. -/
def nativeRunMove (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) : Position 3 × PhysicalTile 3 Label :=
  ((rawRunMove p s b i).1,
    changedStoreTile p s b (rawRunMove p s b i).1 (rawRunMove p s b i).2)

end Tile.Construction.Passes.Fan.NorthRunReceivers


