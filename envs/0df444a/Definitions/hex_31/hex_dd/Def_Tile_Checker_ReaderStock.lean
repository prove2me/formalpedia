-- Prove2me | Definitions.hex_31.hex_dd.Def_Tile_Checker_ReaderStock
-- name    : Tile_Checker_ReaderStock
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:36:47.841091+00:00
-- url     : https://prove2.me/theorems/31dd3573-35f4-47b6-8aed-a36bc0652289
-- title:
--   Tile.Checker.ReaderStock
-- statement:
--   Shared-record rows and reader references.
--
--   Definition layer of module `Tile.Checker.ReaderStock` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/ReaderStock.lean

import Definitions.hex_d8.hex_1f.Def_Tile_Checker_TreeStock
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Tile.Checker.ReaderStock

open Tile.Geometry TreeStock

/-- The seven existing geometry alternatives, intrinsically indexed by
the bit controlling the sixth reader position. -/
inductive GeometryKind : Bool → Type where
  | g0 : GeometryKind false
  | g1 : GeometryKind true
  | g2 : GeometryKind true
  | g3 : GeometryKind false
  | g4 : GeometryKind false
  | g5 : GeometryKind false
  | g6 : GeometryKind true

/-- Preserve the existing qgeoOf/qgeom numeric tags. -/
def GeometryKind.ordinal : {bit : Bool} → GeometryKind bit → Nat
  | _, .g0 => 0
  | _, .g1 => 1
  | _, .g2 => 2
  | _, .g3 => 3
  | _, .g4 => 4
  | _, .g5 => 5
  | _, .g6 => 6

/-- All geometry differences after the fixed reader prefix remain data. -/
structure GeometryCatalog where
  tail0 : List (Position 3)
  tail1 : List (Position 3)
  tail2 : List (Position 3)
  tail3 : List (Position 3)
  tail4 : List (Position 3)
  tail5 : List (Position 3)
  tail6 : List (Position 3)

/-- The first six source-reader positions, including the read-bit branch. -/
def readerPrefix (bit : Bool) : List (Position 3) :=
  [pos (-1) 1 1, pos 0 1 1, pos 1 1 1, pos 1 1 0, pos 2 1 0,
    pos 2 (if bit then 2 else 0) 0]

/-- A geometry retains its exact ordered suffix after the common prefix. -/
def GeometryKind.coordinates (catalog : GeometryCatalog) {bit : Bool}
    (kind : GeometryKind bit) : List (Position 3) :=
  readerPrefix bit ++ match kind with
    | .g0 => catalog.tail0
    | .g1 => catalog.tail1
    | .g2 => catalog.tail2
    | .g3 => catalog.tail3
    | .g4 => catalog.tail4
    | .g5 => catalog.tail5
    | .g6 => catalog.tail6

/-- The public qgeom convention, including its original empty default. -/
def GeometryCatalog.at (catalog : GeometryCatalog) : Nat → List (Position 3)
  | 0 => GeometryKind.g0.coordinates catalog
  | 1 => GeometryKind.g1.coordinates catalog
  | 2 => GeometryKind.g2.coordinates catalog
  | 3 => GeometryKind.g3.coordinates catalog
  | 4 => GeometryKind.g4.coordinates catalog
  | 5 => GeometryKind.g5.coordinates catalog
  | 6 => GeometryKind.g6.coordinates catalog
  | _ => []

namespace Reader

end Reader

end Tile.Checker.ReaderStock


