-- Prove2me | Definitions.hex_c5.hex_5a.Def_Tile_ATAM_GlueLift
-- name    : Tile_ATAM_GlueLift
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:10:01.031605+00:00
-- url     : https://prove2.me/theorems/c55a7813-f31e-4491-a24f-b7a290e48444
-- title:
--   Tile.ATAM.GlueLift
-- statement:
--   Carrying a system along an injective glue map.
--
--   Definition layer of module `Tile.ATAM.GlueLift` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/GlueLift.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_af.hex_6c.Def_Tile_ATAM_TileType
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace Tile

namespace ATAM

namespace GlueLift

open Tile.Geometry

variable {d : ℕ} {SourceLabel TargetLabel : Type*}

/-- Rename one face. -/
def liftTile (iota : SourceLabel → TargetLabel)
    (t : TileType d (GluePort SourceLabel)) : TileType d (GluePort TargetLabel) :=
  fun e => (t e).map iota

@[simp] theorem liftTile_apply (iota : SourceLabel → TargetLabel)
    (t : TileType d (GluePort SourceLabel)) (e : Direction d) :
    liftTile iota t e = (t e).map iota := rfl

variable [DecidableEq SourceLabel] [DecidableEq TargetLabel]

end GlueLift

end ATAM

end Tile


