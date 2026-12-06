-- Prove2me | Definitions.hex_5e.hex_67.Def_Tile_Construction_Native_RetentionHome
-- name    : Tile_Construction_Native_RetentionHome
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:15:08.101264+00:00
-- url     : https://prove2.me/theorems/5e676dc1-0870-4d0d-a23f-0502d1e69d54
-- title:
--   Tile.Construction.Native.RetentionHome
-- statement:
--   Retention by support home (the source analysis §3–§4).
--
--   Definition layer of module `Tile.Construction.Native.RetentionHome` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/RetentionHome.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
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
import Mathlib.Data.List.OfFn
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

namespace Tile.Construction.Native.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks

section Keeper

variable {simulatorDim targetDim : ℕ} {scale : ℕ+} {SL TL : Type*}
  [DecidableEq SL] [DecidableEq TL]
  (S : System simulatorDim SL)
  (R : Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SL)) (TileType targetDim (GluePort TL)))
  (slice : SliceEmbedding targetDim simulatorDim)
  (anchor : Offset simulatorDim scale)

variable {S R slice anchor}

end Keeper

section Transit

variable {simulatorDim targetDim : ℕ} {scale : ℕ+} {SL TL : Type*}
  [DecidableEq SL] [DecidableEq TL]
  {S : System simulatorDim SL}
  {R : Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SL)) (TileType targetDim (GluePort TL))}
  {slice : SliceEmbedding targetDim simulatorDim}
  {anchor : Offset simulatorDim scale}

/-- the source analysis's `Transit`: `p` is an output cell of sender block `b` lying outside
`b`'s geometric block.  `OutCells` is abstract here; the concrete R5 masks
(TDN/FUP/FAN/OUT/LIFT/TRAVEL/DELAY/TDM template occurrences) are not defined. -/
def outTransit (scale : ℕ+) (OutCells : Position simulatorDim → Set (Position simulatorDim))
    (b p : Position simulatorDim) : Prop :=
  p ∈ OutCells b ∧ blockIndex scale p ≠ b

end Transit

end Tile.Construction.Native.RetentionHome


