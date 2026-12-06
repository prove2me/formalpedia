-- Prove2me | Definitions.hex_e0.hex_96.Def_Tile_Construction_Passes_Fan_ReleaseTailPrefix
-- name    : Tile_Construction_Passes_Fan_ReleaseTailPrefix
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:22:57.546797+00:00
-- url     : https://prove2.me/theorems/e0963d01-c9c5-4eb9-8dba-45954e914fa6
-- title:
--   Tile.Construction.Passes.Fan.ReleaseTailPrefix
-- statement:
--   Every private edge of the finite source tail has the same unique next-row.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.ReleaseTailPrefix` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/ReleaseTailPrefix.lean

import Definitions.hex_b3.hex_39.Def_Tile_Construction_Passes_Tdn_Route_grp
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

namespace Tile.Construction.Passes.Fan.ReleaseTailPrefix

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station

def tailNext (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    Fin (tailPoints 31).length := ⟨i.val + 1,hi⟩

def tailDirection (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) : Direction 3 :=
  toward (point (tailPoints 31) i) (point (tailPoints 31) (tailNext i hi))

def tailPosition (i : Fin (tailPoints 31).length) : Position 3 :=
  let q := point (tailPoints 31) i
  pos q.1 q.2.1 q.2.2

def tailOccupied (i : Fin (tailPoints 31).length) : Finset (Position 3) :=
  insert (pos 31 1 0)
    (((tailPoints 31).take i.val).map fun q => pos q.1 q.2.1 q.2.2).toFinset

def tailMove (p : Parity) (i : Fin (tailPoints 31).length) :
    Position 3 × PhysicalTile 3 Label :=
  (tailPosition i, roleTile p (.tail i))

/-- The total Nat-indexed move function is used only inside a bounded source
range; its fallback branch is outside the tail and never enters the route. -/
def tailMoveNat (p : Parity) (k : Nat) : Position 3 × PhysicalTile 3 Label :=
  if h : k < (tailPoints 31).length then tailMove p ⟨k,h⟩
  else tailMove p ⟨0,by decide⟩

end Tile.Construction.Passes.Fan.ReleaseTailPrefix


