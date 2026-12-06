-- Prove2me | Definitions.hex_3e.hex_d7.Def_Tile_Blocks_BlockLocality
-- name    : Tile_Blocks_BlockLocality
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:36:12.158883+00:00
-- url     : https://prove2.me/theorems/3ed7b905-6748-485b-831b-2550a9ba24bd
-- title:
--   Tile.Blocks.BlockLocality
-- statement:
--   K7 block locality.
--
--   Definition layer of module `Tile.Blocks.BlockLocality` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Blocks/BlockLocality.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_77.hex_db.Def_Tile_ATAM_Transitivity
import Definitions.hex_16.hex_bc.Def_Tile_Blocks_Representation
import Definitions.hex_10.hex_e9.Def_Tile_Blocks_Content_part2
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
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

open ATAM

/-- A represented target coordinate whose sampled block is not the placement's
Euclidean owner block is unchanged by that placement.

This uses only the definition of `represented`; representation monotonicity is
not needed. -/
theorem represented_place_of_blockIndex_ne
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Blocks.Representation simulatorDim targetDim scale
      simulatorTile targetTile)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator :
      Configuration (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) (value : simulatorTile)
    (q : Geometry.Position targetDim)
    (hblock : Blocks.blockIndex scale p ≠ slice.embed q) :
    R.represented slice (simulator.place p value) q =
      R.represented slice simulator q := by
  change R.decode
      (Blocks.extract scale (simulator.place p value) (slice.embed q)) =
    R.decode (Blocks.extract scale simulator (slice.embed q))
  exact congrArg R.decode
    (Blocks.extract_place_of_blockIndex_ne
      scale simulator p value (slice.embed q) hblock)

/-- If a target coordinate really changes under one physical placement, its
embedded target-block coordinate is the placement's Euclidean owner block. -/
theorem represented_place_changed_blockIndex
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Blocks.Representation simulatorDim targetDim scale
      simulatorTile targetTile)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator :
      Configuration (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) (value : simulatorTile)
    (q : Geometry.Position targetDim)
    (hchange :
      R.represented slice (simulator.place p value) q ≠
        R.represented slice simulator q) :
    slice.embed q = Blocks.blockIndex scale p := by
  by_contra hne
  apply hchange
  exact represented_place_of_blockIndex_ne
    R slice simulator p value q (Ne.symm hne)

/-- One physical placement changes at most one represented target coordinate.
The conclusion is pairwise uniqueness, avoiding any finiteness assumption on
the target lattice. -/
theorem represented_place_changes_at_most_one
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Blocks.Representation simulatorDim targetDim scale
      simulatorTile targetTile)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator :
      Configuration (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) (value : simulatorTile)
    {q r : Geometry.Position targetDim}
    (hq :
      R.represented slice (simulator.place p value) q ≠
        R.represented slice simulator q)
    (hr :
      R.represented slice (simulator.place p value) r ≠
        R.represented slice simulator r) :
    q = r := by
  exact Blocks.SliceEmbedding.embed_injective slice
    ((represented_place_changed_blockIndex
      R slice simulator p value q hq).trans
      (represented_place_changed_blockIndex
        R slice simulator p value r hr).symm)

/-- The unique Euclidean macroblock containing the physical cell placed by a
genuine source event. -/
def ownerBlock
    {d : ℕ} {Label : Type*} [DecidableEq Label]
    {S : System d Label} {before after : S.State}
    (scale : ℕ+)
    (event : System.OneStepEvent S before after) : Geometry.Position d :=
  Blocks.blockIndex scale event.position

end Tile.Blocks


