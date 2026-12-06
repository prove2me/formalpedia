-- Prove2me | Definitions.hex_c3.hex_17.Def_Tile_Construction_Passes_Fup_RouteTables
-- name    : Tile_Construction_Passes_Fup_RouteTables
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:28:41.935058+00:00
-- url     : https://prove2.me/theorems/c317e666-45df-4fc4-ba4b-d5c5aa118b12
-- title:
--   Tile.Construction.Passes.Fup.RouteTables
-- statement:
--   FUP return-route tables for every state and parity (BOARD P11).
--
--   Definition layer of module `Tile.Construction.Passes.Fup.RouteTables` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/RouteTables.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_73.hex_13.Def_Tile_Construction_Passes_Fup_Tables
import Definitions.hex_bc.hex_c7.Def_Tile_Construction_Passes_Fup_Stock
import Aesop.Search.Queue
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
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
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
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

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Tables

/-- Translate a numeric entry by `dx` in `x`. -/
def shiftX (dx : ℤ) (e : Entry) : Entry := (e.1 + dx, e.2.1, e.2.2.1, e.2.2.2)

/-- The generated `segEast` piece, own frame. -/
def segEastRaw (j : Fin 9) (p : Bool) : List Entry :=
  match j.val, p with
  | 0, false => j1ESegEast
  | 0, true => j1OSegEast
  | 1, false => j2ESegEast
  | 1, true => j2OSegEast
  | 2, false => j3ESegEast
  | 2, true => j3OSegEast
  | 3, false => j4ESegEast
  | 3, true => j4OSegEast
  | 4, false => j5ESegEast
  | 4, true => j5OSegEast
  | 5, false => j6ESegEast
  | 5, true => j6OSegEast
  | 6, false => j7ESegEast
  | 6, true => j7OSegEast
  | 7, false => j8ESegEast
  | 7, true => j8OSegEast
  | 8, false => j9ESegEast
  | 8, true => j9OSegEast
  | _, _ => []

/-- The generated `segWest` piece, own frame. -/
def segWestRaw (j : Fin 9) (p : Bool) : List Entry :=
  match j.val, p with
  | 0, false => j1ESegWest
  | 0, true => j1OSegWest
  | 1, false => j2ESegWest
  | 1, true => j2OSegWest
  | 2, false => j3ESegWest
  | 2, true => j3OSegWest
  | 3, false => j4ESegWest
  | 3, true => j4OSegWest
  | 4, false => j5ESegWest
  | 4, true => j5OSegWest
  | 5, false => j6ESegWest
  | 5, true => j6OSegWest
  | 6, false => j7ESegWest
  | 6, true => j7OSegWest
  | 7, false => j8ESegWest
  | 7, true => j8OSegWest
  | 8, false => j9ESegWest
  | 8, true => j9OSegWest
  | _, _ => []

/-- The generated `head` piece, own frame. -/
def headRaw (j : Fin 9) (p : Bool) : List Entry :=
  match j.val, p with
  | 0, false => j1EHead
  | 0, true => j1OHead
  | 1, false => j2EHead
  | 1, true => j2OHead
  | 2, false => j3EHead
  | 2, true => j3OHead
  | 3, false => j4EHead
  | 3, true => j4OHead
  | 4, false => j5EHead
  | 4, true => j5OHead
  | 5, false => j6EHead
  | 5, true => j6OHead
  | 6, false => j7EHead
  | 6, true => j7OHead
  | 7, false => j8EHead
  | 7, true => j8OHead
  | 8, false => j9EHead
  | 8, true => j9OHead
  | _, _ => []

/-- The return prefix in the last station's frame. -/
def prefixTable (j : Fin 9) (p : Bool) : List Entry := (firstTable j p).map (shiftX 31)

/-- The segment in its own station frame: `east = true` for the east segment. -/
def segTable (j : Fin 9) (p east : Bool) : List Entry :=
  (if east then segEastRaw j p else segWestRaw j p).map (shiftX 31)

/-- The head in the westmost station's frame. -/
def headTable (j : Fin 9) (p : Bool) : List Entry := (headRaw j p).map (shiftX (-1))

/-- The head without its last tile. -/
def headBody (j : Fin 9) (p : Bool) : List Entry := (headTable j p).dropLast

/-- The last head tile. -/
def headLast (j : Fin 9) (p : Bool) : Entry := (headTable j p).getLastD (0, 0, 0, 0)

/-- Stock row of a segment's first tile. -/
def segRow (j : Fin 9) (p east : Bool) : ℕ := ((segTable j p east).headD (0, 0, 0, 0)).row

/-- Stock row of the head's first tile. -/
def headRow (j : Fin 9) (p : Bool) : ℕ := ((headTable j p).headD (0, 0, 0, 0)).row

/-- The exit of the prefix: the east segment's first tile. -/
def prefixExit (j : Fin 9) (p : Bool) : Entry := (31, 8, 4, segRow j p true)

/-- The exit of a segment: nonfinal, the next (west) segment's first tile
one pitch west; final, the head's first tile. -/
def segExit (j : Fin 9) (p final : Bool) : Entry :=
  if final then (-1, 8, 6, headRow j p) else (-1, 8, 4, segRow j p false)

end Tile.Construction.Passes.Fup.RouteTables


