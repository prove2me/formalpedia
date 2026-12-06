-- Prove2me | Definitions.hex_1c.hex_aa.Def_Tile_Construction_Return_SourceDecomposition
-- name    : Tile_Construction_Return_SourceDecomposition
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:27:36.676798+00:00
-- url     : https://prove2.me/theorems/1caa7be5-8986-42a8-bc67-3050093be65f
-- title:
--   Tile.Construction.Return.SourceDecomposition
-- statement:
--   RET source decomposition at frame zero. `Tile.Construction.Return.RoleData` contains only the.
--
--   Definition layer of module `Tile.Construction.Return.SourceDecomposition` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/SourceDecomposition.lean

import Definitions.hex_9e.hex_72.Def_Tile_Construction_Return_Generated
import Definitions.hex_13.hex_49.Def_Tile_Construction_Return_RoleData
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Return.SourceDecomposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

def sourceTile? (i : Fin 305) :
    Option (PhysicalTile 3 Tile.Construction.Return.Generated.Label) :=
  (Tile.Construction.Return.Generated.tileRows[i.val]?).map
    Tile.Construction.Return.Generated.TileRow.toPhysical

def sourceName (i : Tile.Construction.Return.Generated.Label) : String :=
  Tile.Construction.Return.RoleData.labelName i

def stripDriver (s : String) : String :=
  if s = "c43-r1-PRB:win-climb[in]" then "c43-r1-win-climb[in]"
  else s.replace "c43-r1-RET:" "c43-r1-"

def repairName (i : Tile.Construction.Return.Generated.Label) : String :=
    stripDriver (sourceName i) ++ "#side0"

def repairTile? (i : Fin 305) : Option (PhysicalTile 3 String) :=
  (sourceTile? i).map (GlueLift.liftTile repairName)

def syntheticCDTiles : Finset (PhysicalTile 3 Tile.Construction.Return.Generated.Label) :=
  (Tile.Construction.Return.RoleData.syntheticCD.filterMap sourceTile?).toFinset

def nativeSet : Finset (PhysicalTile 3 Tile.Construction.Return.Generated.Label) :=
  Tile.Construction.Return.Generated.tileSet \ syntheticCDTiles

def nativeTyped : Tile.Construction.Family.Family Tile.Construction.Return.Generated.Label :=
    Tile.Construction.Family.Family.ofFinset nativeSet

def native255 : Tile.Construction.Family.Family String :=
  nativeTyped.map (GlueLift.liftTile sourceName)

def walk11Continuation : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.ofList
      (Tile.Construction.Return.RoleData.walk11Continuation.filterMap repairTile?)

def retAin0? : Option (PhysicalTile 3 String) :=
  repairTile? Tile.Construction.Return.RoleData.ain0

def walk11ContinuationNoAin0 : Tile.Construction.Family.Family String :=
  walk11Continuation.restrict fun i => some (walk11Continuation.gen i) ≠ retAin0?

def realC : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.ofList (Tile.Construction.Return.RoleData.realC.filterMap
      repairTile?)

def realD : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.ofList (Tile.Construction.Return.RoleData.realD.filterMap
      repairTile?)

def repair194 : Tile.Construction.Family.Family String :=
  (walk11ContinuationNoAin0.union realC).union realD

def base : Tile.Construction.Family.Family String := native255.union repair194

end Tile.Construction.Return.SourceDecomposition


