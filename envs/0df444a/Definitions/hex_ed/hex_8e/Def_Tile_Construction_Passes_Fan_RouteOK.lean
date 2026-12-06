-- Prove2me | Definitions.hex_ed.hex_8e.Def_Tile_Construction_Passes_Fan_RouteOK
-- name    : Tile_Construction_Passes_Fan_RouteOK
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:05:19.964518+00:00
-- url     : https://prove2.me/theorems/ed8e8de4-18f5-4db6-9fc2-859faf48d1e2
-- title:
--   Tile.Construction.Passes.Fan.RouteOK
-- statement:
--   A source-native route certificate for the complete 63-tile guide component.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.RouteOK` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/RouteOK.lean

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

namespace Tile.Construction.Passes.Fan.RouteOK

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

/-- Total indexing is used only below 63 in the route proof. -/
def guideIndex (i : Nat) : Fin 63 := ⟨i % 63, Nat.mod_lt _ (by decide)⟩

def guidePos (i : Nat) : Position 3 :=
  let q := thisPoint (guideIndex i)
  pos q.1 q.2.1 q.2.2

def guideMove (p : Parity) (s : State) (i : Nat) : PhysicalMove 3 Label :=
  (guidePos i, guideTile p s (guideIndex i))

/-- The source entrance and precisely the already traversed guide cells. -/
def guideOccupied (i : Nat) : Finset (Position 3) :=
  insert (pos 7 1 0) ((Finset.range i).image guidePos)

end Tile.Construction.Passes.Fan.RouteOK


