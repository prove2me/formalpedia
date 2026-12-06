-- Prove2me | Definitions.hex_bc.hex_d4.Def_Tile_Checker_TreeStockFast
-- name    : Tile_Checker_TreeStockFast
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:17:24.31946+00:00
-- url     : https://prove2.me/theorems/bcd4cba1-7235-447b-9691-5596bffea925
-- title:
--   Tile.Checker.TreeStockFast
-- statement:
--   The numeric route check with positions compared as integer triples.
--
--   Definition layer of module `Tile.Checker.TreeStockFast` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/TreeStockFast.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_a8.hex_ba.Def_Tile_Geometry_Position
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

namespace Tile.Checker.TreeStock

open Tile.Geometry

/-- The coordinate triple of a cell. -/
def tripleKey (p : Position 3) : ℤ × ℤ × ℤ := (p 0, p 1, p 2)

namespace Stock

end Stock

end Tile.Checker.TreeStock


