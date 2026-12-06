-- Prove2me | Definitions.hex_4c.hex_dc.Def_Tile_Construction_Passes_Fup_Restrict
-- name    : Tile_Construction_Passes_Fup_Restrict
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:20:32.243159+00:00
-- url     : https://prove2.me/theorems/4cdcb316-2aca-4f69-b93f-8585ff5f9a2d
-- title:
--   Tile.Construction.Passes.Fup.Restrict
-- statement:
--   The FUP restrict: dropping the two FAN launch receivers (U4-LEAN-PLAN §8).
--
--   Definition layer of module `Tile.Construction.Passes.Fup.Restrict` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/Restrict.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_db.hex_68.Def_Tile_Construction_Passes_Fup_PieceGenerated
import Aesop.Search.Queue
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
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
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Restrict

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated (tileRows tileSet stockCount TileRow)

/-- The two excluded rows: the last two of `tileRows`, exactly `fanLaunchE`'s
and `fanLaunchO`'s row (`7884`, `7885`). -/
def excludedRows : List TileRow := tileRows.drop 7884

/-- **The two excluded rows, as physical tiles.** -/
def excludedTiles : Finset Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile :=
  (excludedRows.map TileRow.toPhysical).toFinset

/-- **The genuine FUP0 stock**: the leaf with the two foreign FAN0 rows
dropped. -/
def fupRestricted : Finset Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile :=
  tileSet \ excludedTiles

/-- **The restricted family.** The wrapper keeps the generated stock opaque
to type inspection; `fupFamily_eq` exposes its unchanged definition in proofs. -/
@[irreducible] def fupFamily :
    Tile.Construction.Family.Family Tile.Construction.Passes.Fup.PieceGenerated.Label :=
  Tile.Construction.Family.Family.ofFinset fupRestricted

end Tile.Construction.Passes.Fup.Restrict


