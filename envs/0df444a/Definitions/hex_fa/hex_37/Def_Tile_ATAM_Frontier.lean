-- Prove2me | Definitions.hex_fa.hex_37.Def_Tile_ATAM_Frontier
-- name    : Tile_ATAM_Frontier
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:11:43.520046+00:00
-- url     : https://prove2.me/theorems/fa373aa8-ad2d-4fbe-ba42-a11c3115f92d
-- title:
--   Tile.ATAM.Frontier
-- statement:
--   The attachment frontier, maintained rather than recomputed.
--
--   Definition layer of module `Tile.ATAM.Frontier` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/Frontier.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

/-- **The tiles a newly exposed face admits.**  The face is `u`'s face along
`e`; a tile joins it through its own face along `e.opposite`. -/
def incomingTiles (S : System d Label) (u : TileType d (GluePort Label))
    (e : Geometry.Direction d) : Finset (TileType d (GluePort Label)) :=
  S.tileSet.filter fun t => 0 < S.glue.interactionLaw.strength (t e.opposite) (u e)

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile


