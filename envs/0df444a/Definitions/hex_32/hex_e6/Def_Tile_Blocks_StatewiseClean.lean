-- Prove2me | Definitions.hex_32.hex_e6.Def_Tile_Blocks_StatewiseClean
-- name    : Tile_Blocks_StatewiseClean
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:17:21.565155+00:00
-- url     : https://prove2.me/theorems/32e608e3-06a9-4d47-b890-6ce57d261431
-- title:
--   Tile.Blocks.StatewiseClean
-- statement:
--   Generic statewise cleanliness interfaces, retaining their original names. -/.
--
--   Definition layer of module `Tile.Blocks.StatewiseClean` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Blocks/StatewiseClean.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_21.hex_25.Def_Tile_Blocks_Clean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Blocks

namespace DynamicalObligations

open Tile.ATAM

section Clean

open Tile.Blocks

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {Label TargetLabel : Type*} [DecidableEq Label]

/-- The per-cell form of the clean condition: whatever block this occupied
cell belongs to is near-represented. -/
def BlockNearRepresented
    (R : Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort Label)) (TileType targetDim (GluePort TargetLabel)))
    (slice : SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim Label)
    (state : S.State) (q : Geometry.Position simulatorDim)
    (_tile : TileType simulatorDim (GluePort Label)) : Prop :=
  ∀ p, q ∈ cells scale p → NearRepresented slice (R.represented slice state.1) p

end Clean

end DynamicalObligations

end Tile.Blocks


