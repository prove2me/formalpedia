-- Prove2me | Definitions.hex_fd.hex_eb.Def_Tile_Construction_Passes_Fan_HeadSegments
-- name    : Tile_Construction_Passes_Fan_HeadSegments
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:22:39.744808+00:00
-- url     : https://prove2.me/theorems/fdeb20e2-ad79-451f-ad00-8e85b807eea0
-- title:
--   Tile.Construction.Passes.Fan.HeadSegments
-- statement:
--   Source-indexed geometry for the three straight head segments. The fork.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.HeadSegments` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/HeadSegments.lean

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

namespace Tile.Construction.Passes.Fan.HeadSegments

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

def headNext (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    Fin (headPoints (-1)).length := ⟨i.val + 1, hi⟩

def headDirection (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) : Direction 3 :=
  toward (point (headPoints (-1)) i) (point (headPoints (-1)) (headNext i hi))

def headPosition (i : Fin (headPoints (-1)).length) : Position 3 :=
  let q := point (headPoints (-1)) i
  pos q.1 q.2.1 q.2.2

def headMove (p : Parity) (i : Fin (headPoints (-1)).length) :
    PhysicalMove 3 Label :=
  (headPosition i, roleTile p (.head i))

def headPositionNat (k : Nat) : Position 3 :=
  if h : k < (headPoints (-1)).length then headPosition ⟨k,h⟩
  else pos 0 0 0

/-- The entry parent and all previously traversed head cells. Pending gates
are not included; they remain vacant and enabled beside later segments. -/
def headOccupied (i : Fin (headPoints (-1)).length) : Finset (Position 3) :=
  insert (pos (-1) 8 5) ((Finset.range i.val).image headPositionNat)

end Tile.Construction.Passes.Fan.HeadSegments


