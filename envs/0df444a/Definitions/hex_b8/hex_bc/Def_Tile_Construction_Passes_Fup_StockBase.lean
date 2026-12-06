-- Prove2me | Definitions.hex_b8.hex_bc.Def_Tile_Construction_Passes_Fup_StockBase
-- name    : Tile_Construction_Passes_Fup_StockBase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:21:27.407807+00:00
-- url     : https://prove2.me/theorems/b8bc41c7-98b0-408b-9255-755591fe2e34
-- title:
--   Tile.Construction.Passes.Fup.StockBase
-- statement:
--   The FUP stock: shared base definitions.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.StockBase` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/StockBase.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_db.hex_68.Def_Tile_Construction_Passes_Fup_PieceGenerated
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
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

def blankTileRow : TileRow := ⟨0, 0, 0, 0, 0, 0⟩

def tileRowArray : Array TileRow := tileRows.toArray

/-- The physical tile of stock row `i` (the blank tile past the end). -/
def inventoryTileAt (i : Nat) : PhysicalTile :=
  ((tileRowArray[i]?).getD blankTileRow).toPhysical

/-- The numeric code of a glue port (`0` for blank). -/
def faceCode : GluePort Label → Nat
  | none => 0
  | some label => label.val + 1

theorem tileRows_length : tileRows.length = stockCount :=
    Tile.Construction.Passes.Fup.G4Rows.tileRowsG_length

theorem inventoryTileAt_eq_get (i : Nat) (hi : i < tileRows.length) :
    inventoryTileAt i = (tileRows[i]'hi).toPhysical := by
  unfold inventoryTileAt tileRowArray
  rw [List.getElem?_toArray, List.getElem?_eq_getElem hi]
  rfl

/-- Every in-range row is a tile of the stock. -/
theorem inventoryTileAt_mem (i : Nat) (hi : i < stockCount) : inventoryTileAt i ∈ tileSet := by
  have hil : i < tileRows.length := by rw [tileRows_length]; exact hi
  rw [inventoryTileAt_eq_get i hil]
  show _ ∈ (tileRows.map TileRow.toPhysical).toFinset
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hil, rfl⟩)

/-- The face codes of the stock along one direction, row by row, as a list. -/
def directionCodes (direction : Direction 3) : List Nat :=
  tileRows.map fun r => faceCode (r.toPhysical direction)

def indexedDirectionEntries (direction : Direction 3)
    (fiber : GluePort Label → Finset PhysicalTile) :
    Finset (PortEntry (d := 3) (Label := Label)) :=
  (Finset.univ : Finset (GluePort Label)).biUnion fun port =>
    (fiber port).image fun tile => ((direction, port), tile)

def expectedDirectionEntries (direction : Direction 3) :
    Finset (PortEntry (d := 3) (Label := Label)) :=
  tileSet.image fun tile => ((direction, tile direction), tile)

end Tile.Construction.Passes.Fup.PieceGenerated


