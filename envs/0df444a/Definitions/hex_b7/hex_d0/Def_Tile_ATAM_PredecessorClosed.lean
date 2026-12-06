-- Prove2me | Definitions.hex_b7.hex_d0.Def_Tile_ATAM_PredecessorClosed
-- name    : Tile_ATAM_PredecessorClosed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:13:14.191317+00:00
-- url     : https://prove2.me/theorems/b7d0cc48-1f4c-443b-b09e-97be9725aa41
-- title:
--   Tile.ATAM.PredecessorClosed
-- statement:
--   Predecessor-closed control protocols.
--
--   Definition layer of module `Tile.ATAM.PredecessorClosed` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/PredecessorClosed.lean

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

set_option autoImplicit false

namespace Tile.ATAM.System

open Tile.ATAM

open Tile.Geometry

variable {d : ℕ} {Label Role : Type*} [DecidableEq Label]

/-- Every occurrence of a protocol role has an occupied cell on its declared
predecessor face.  The occupant's value is intentionally left unspecified. -/
def PredecessorClosed
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  ∀ position role,
    assembly position = some (tileOf role) →
      assembly (Position.translate (predecessorDirection role).step position) ≠
        none

/-- Physical orientation contract for a protocol inventory.  A positive
neighbour is either on the node's predecessor face or is a protocol child
whose own predecessor face points back to the node. -/
def PositiveNeighbourOriented (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d) : Prop :=
  ∀ role neighbour direction,
    neighbour ∈ S.tileSet →
    0 < bondStrength S.glue.interactionLaw (tileOf role) neighbour direction →
      direction = predecessorDirection role ∨
        ∃ child,
          neighbour = tileOf child ∧
            direction.opposite = predecessorDirection child

end Tile.ATAM.System


