-- Prove2me | Definitions.hex_b6.hex_03.Def_Tile_Construction_Passes_Fan_ForkExit
-- name    : Tile_Construction_Passes_Fan_ForkExit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:32:32.354806+00:00
-- url     : https://prove2.me/theorems/b6038aff-0565-4d93-832d-631cd257a0e5
-- title:
--   Tile.Construction.Passes.Fan.ForkExit
-- statement:
--   Source-native FAN fork exit receivers.  The two live fork ports are.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.ForkExit` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/ForkExit.lean

import Definitions.hex_c9.hex_1e.Def_Tile_Construction_Passes_Fan_Driver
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

set_option linter.unusedSimpArgs false

set_option linter.unreachableTactic false

namespace Tile.Construction.Passes.Fan.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralGuide Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Driver

def NoLo3Zm (t : PhysicalTile 3 Label) : Prop :=
  ∀ p s, t zm ≠ some (.north (.lo p s 3))

def NoResetYm (t : PhysicalTile 3 Label) : Prop :=
  ∀ p key, t ym ≠ some (.resetStart p key)

def NoDormantYm (t : PhysicalTile 3 Label) : Prop :=
  ∀ p s, t ym ≠ some (.resetStart p (.dormant s))

/-- The actual source prefix is all native station rows followed by the guide;
the fork is appended once after this prefix. -/
def forkPrefix (p : Parity) (s : State) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  nativeStationPiece p s b ++ guidePiece p (nextState s b)

def forkOccupied (p : Parity) (s : State) (b final : Bool) :
    Finset (Position 3) :=
  ((fanDriver p).carried s b final ∪ (fanDriver p).parent s b final) ∪
    ((forkPrefix p s b).map Prod.fst).toFinset

end Tile.Construction.Passes.Fan.StationRoute


