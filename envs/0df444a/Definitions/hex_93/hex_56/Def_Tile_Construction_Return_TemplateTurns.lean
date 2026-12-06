-- Prove2me | Definitions.hex_93.hex_56.Def_Tile_Construction_Return_TemplateTurns
-- name    : Tile_Construction_Return_TemplateTurns
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:28:17.966896+00:00
-- url     : https://prove2.me/theorems/935608de-a8b2-473f-b508-66b77524e30a
-- title:
--   Tile.Construction.Return.TemplateTurns
-- statement:
--   The winner-return templates as polylines through their turning points.
--
--   Definition layer of module `Tile.Construction.Return.TemplateTurns` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/TemplateTurns.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f9.hex_c4.Def_Tile_Geometry_Segments
import Aesop.Search.Queue
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Basic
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
import Mathlib.Algebra.Order.AbsoluteValue.Basic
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
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Return.TemplateTurns

open Tile.Geometry.Segments (Pt polyline)

/-- Turning points of the start route (claim to the A fork). -/
def startTurns : List Pt := [(49, 39, 1), (49, 39, 12), (49, 8, 12), (0, 8, 12)]

/-- Turning points of the A fork. -/
def ainForkTurns : List Pt := [(-1, 8, 12), (-2, 8, 12), (-2, 8, 5), (-1, 8, 5)]

/-- Turning points of the A continuation. -/
def acontTurns : List Pt := [(31, 8, 4), (2, 8, 4), (2, 8, 5), (0, 8, 5), (0, 8, 12)]

/-- Turning points of the A stop. -/
def astopTurns : List Pt := [(-1, 8, 6), (-1, 7, 6), (-2, 7, 6), (-2, 3, 6), (-2, 3, 12)]

/-- Turning points of the B fork. -/
def binForkTurns : List Pt :=
  [(-2, 2, 12), (-2, 2, 11), (1, 2, 11), (1, 4, 11), (1, 4, 1), (0, 4, 1), (0, 4, -1)]

/-- Turning points of the B continuation. -/
def bcontTurns : List Pt := [(0, 20, -1), (0, 17, -1), (-2, 17, -1), (-2, 3, -1), (-2, 3, 12)]

/-- Turning points of the B stop. -/
def bstopTurns : List Pt :=
  [(-1, 4, -1), (-1, 5, -1), (1, 5, -1), (1, 5, 3), (-1, 5, 3), (-1, 2, 3), (-2, 2, 3),
    (-2, -4, 3), (-2, -4, 12)]

end Tile.Construction.Return.TemplateTurns


