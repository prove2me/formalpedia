-- Prove2me | Definitions.hex_74.hex_55.Def_Tile_Construction_Passes_Fan_StoreRoute
-- name    : Tile_Construction_Passes_Fan_StoreRoute
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:17:48.348177+00:00
-- url     : https://prove2.me/theorems/7455ba2e-5c79-4310-8616-3ea895d1f1df
-- title:
--   Tile.Construction.Passes.Fan.StoreRoute
-- statement:
--   Source decomposition and composition of the native FAN store route.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.StoreRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/StoreRoute.lean

import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

/-- Ground start, optional odd repair, and the vertical start/corner pair. -/
def startMoves (p : Parity) (s : State) (b : Bool) : List (PhysicalMove 3 Label) :=
  [(pos 0 (sourceStartY b) 0,startTile p s b)] ++
    (if p then [(pos (-1) (sourceStartY b) 0,startSecondTile p s b)] else []) ++
    [(pos (storeX p) (sourceStartY b) 1,bridgeStartTile p s b),
     (pos (storeX p) (sourceStartY b) 2,northCornerTile p s b)]

/-- Native translation and patch applied to one raw source occurrence. -/
def patchMove (p : Parity) (s : State) (b : Bool) (m : PhysicalMove 3 Label) :
    PhysicalMove 3 Label :=
  (northShift (sourceStoreY (output s b).1) m.1,changedStoreTile p s b m.1 m.2)

/-- Source insertion rule for the one store bridge. -/
def expandMove (p : Parity) (s : State) (b : Bool) (m : PhysicalMove 3 Label) :
    List (PhysicalMove 3 Label) :=
  if m.1 = pos (storeX p) (sourceStoreY (output s b).1) 2 then
    [storeBridge p s b,patchMove p s b m]
  else [patchMove p s b m]

/-- Native terminal rows, including the final excursion entrance patch. -/
def terminalMoves (p : Parity) (s : State) (b : Bool) : List (PhysicalMove 3 Label) :=
  (if p then oddTerminal p s b else evenTerminal p s b).map (patchMove p s b)

/-- Occupied cells after the checked ground/vertical store start. -/
def afterStart (p : Parity) (s : State) (b : Bool) : Finset (Position 3) :=
  Tile.Construction.Passes.Fan.RouteComposition.occupiedAfter {pos 1 (sourceStartY b) 0}
      (startMoves p s b)

end Tile.Construction.Passes.Fan.StoreRoute


