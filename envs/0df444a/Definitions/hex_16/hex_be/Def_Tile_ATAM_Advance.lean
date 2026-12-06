-- Prove2me | Definitions.hex_16.hex_be.Def_Tile_ATAM_Advance
-- name    : Tile_ATAM_Advance
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:08:55.864884+00:00
-- url     : https://prove2.me/theorems/16be4e13-9d2e-4c7b-b3c3-8ad3edd2a521
-- title:
--   Tile.ATAM.Advance
-- statement:
--   What one placement changes.
--
--   Definition layer of module `Tile.ATAM.Advance` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/Advance.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_5a.hex_bb.Def_Tile_Geometry_Direction
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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

variable {d : ℕ} {PortState : Type*}

/-- The neighbour of a cell in a direction. -/
def nbr (q : Geometry.Position d) (e : Geometry.Direction d) : Geometry.Position d :=
  Geometry.Position.translate e.step q

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile


