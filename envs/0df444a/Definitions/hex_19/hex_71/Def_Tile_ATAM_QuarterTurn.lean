-- Prove2me | Definitions.hex_19.hex_71.Def_Tile_ATAM_QuarterTurn
-- name    : Tile_ATAM_QuarterTurn
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:26:45.014824+00:00
-- url     : https://prove2.me/theorems/1971a574-744b-4eca-9f6d-d483acb6e749
-- title:
--   Tile.ATAM.QuarterTurn
-- statement:
--   Rotating fixed-orientation three-dimensional tile assemblies.
--
--   Definition layer of module `Tile.ATAM.QuarterTurn` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/QuarterTurn.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_59.hex_5d.Def_Tile_Geometry_QuarterTurn
import Definitions.hex_af.hex_6c.Def_Tile_ATAM_TileType
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Tile

namespace ATAM

open Geometry

variable {PortState : Type*}

/-- Rotate a fixed-orientation tile by precomposing its face function with the
inverse direction rotation.  Thus the rotated image of an original face keeps
exactly the original port value. -/
def rotateTile (q : QuarterTurn) (tile : TileType 3 PortState) :
    TileType 3 PortState := fun direction =>
  tile (q.inverse.rotateDirection direction)

/-- A rotated tile read on a rotated face returns the original face value. -/
@[simp]
theorem rotateTile_apply_rotate (q : QuarterTurn)
    (tile : TileType 3 PortState) (direction : Direction 3) :
    rotateTile q tile (q.rotateDirection direction) = tile direction := by
  simp [rotateTile]

end ATAM

end Tile


