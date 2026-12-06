-- Prove2me | Definitions.hex_64.hex_fa.Def_Tile_Simulation_AnchorDecoded
-- name    : Tile_Simulation_AnchorDecoded
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:18:10.871066+00:00
-- url     : https://prove2.me/theorems/64fa32ed-7e7c-429c-8fa4-8a301662e516
-- title:
--   Tile.Simulation.AnchorDecoded
-- statement:
--   The normal form, corrected against the seed the project actually builds.
--
--   Definition layer of module `Tile.Simulation.AnchorDecoded` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/AnchorDecoded.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_16.hex_bc.Def_Tile_Blocks_Representation
import Batteries.Data.Fin.Lemmas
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Infix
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

namespace Tile

namespace Blocks

namespace Representation

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

/-- Every macroblock whose anchor cell is occupied decodes. -/
def AnchorDecoded
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (anchor : Offset simulatorDim scale)
    (cfg : Configuration (Geometry.Position simulatorDim) simulatorTile) : Prop :=
  ∀ y : Geometry.Position targetDim,
    cfg (cellOf scale (slice.embed y) anchor) ≠ none →
      R.represented slice cfg y ≠ none

variable {R : Representation simulatorDim targetDim scale simulatorTile targetTile}
  {slice : SliceEmbedding targetDim simulatorDim}
  {anchor : Offset simulatorDim scale}
  {cfg : Configuration (Geometry.Position simulatorDim) simulatorTile}

end Representation

end Blocks

end Tile

namespace Tile.Blocks.Representation

end Tile.Blocks.Representation


