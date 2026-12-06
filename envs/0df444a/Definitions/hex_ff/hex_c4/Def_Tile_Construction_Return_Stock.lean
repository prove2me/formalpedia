-- Prove2me | Definitions.hex_ff.hex_c4.Def_Tile_Construction_Return_Stock
-- name    : Tile_Construction_Return_Stock
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:38:23.010092+00:00
-- url     : https://prove2.me/theorems/ffc4b05a-59d4-4661-9c30-a938a7258a64
-- title:
--   Tile.Construction.Return.Stock
-- statement:
--   The RET stock: receiver index and integer route checks.
--
--   Definition layer of module `Tile.Construction.Return.Stock` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/Stock.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_9e.hex_72.Def_Tile_Construction_Return_Generated
import Definitions.hex_7e.hex_cc.Def_Tile_Checker_FinitePortIndexRows
import Definitions.hex_e4.hex_4a.Def_Tile_Checker_RowBuckets
import Aesop.Search.Queue
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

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

theorem tileRows_length : tileRows.length = stockCount := by decide +kernel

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

/-- The face codes of the stock along one direction, row by row. -/
def expectedCodes (direction : Direction 3) : Array Nat :=
  (tileRows.map fun r => faceCode (r.toPhysical direction)).toArray

def indexedDirectionEntries (direction : Direction 3)
    (fiber : GluePort Label → Finset PhysicalTile) :
    Finset (PortEntry (d := 3) (Label := Label)) :=
  (Finset.univ : Finset (GluePort Label)).biUnion fun port =>
    (fiber port).image fun tile => ((direction, port), tile)

def expectedDirectionEntries (direction : Direction 3) :
    Finset (PortEntry (d := 3) (Label := Label)) :=
  tileSet.image fun tile => ((direction, tile direction), tile)

/-- The receiver buckets of one direction, computed from the stock's face codes
(`Tile.Checker.RowBuckets.bucketsOf`): bucket `c` lists the rows whose face in direction `d`
has code `c`, increasing.  No bucket is stored and none is decided: `directionEntries_of_buckets`
is proved once from `mem_rowBucketFiber_bucketsOf`. -/
def directionRows (d : Direction 3) : Array (Array Nat) :=
  bucketsOf (expectedCodes d) (labelCount + 1)

/-- The receiver fibre of a port key: the stock tiles whose face in the key's
direction carries the key's port. -/
def portFiber (key : PortKey 3 Label) : Finset PhysicalTile :=
  rowBucketFiber inventoryTileAt faceCode (directionRows key.1) key.2

/-- The receiver index of the RET stock. -/
def portIndex : PortIndex 3 Label where
  keys := Finset.univ
  fiber := portFiber

/-- The receivers of a face of a tile. -/
def receivers (tile : PhysicalTile) (out : Direction 3) : Finset PhysicalTile :=
  match tile out with
  | none => ∅
  | some label => portFiber (out.opposite, some label)

/-- The receiver rows of a face of a tile. -/
def receiverIndices (tile : PhysicalTile) (out : Direction 3) : Array Nat :=
  match tile out with
  | none => #[]
  | some label => indexBucket (directionRows out.opposite) (faceCode (some label))

/-- A lattice cell as an integer triple. -/
abbrev Cell := ℤ × ℤ × ℤ

/-- The lattice position of a cell. -/
def cellPos (c : Cell) : Position 3 := pos c.1 c.2.1 c.2.2

/-- The cell of a template entry. -/
def Entry.cell (e : Entry) : Cell := (e.1, e.2.1, e.2.2.1)

/-- The stock row of a template entry. -/
def Entry.row (e : Entry) : ℕ := e.2.2.2

/-- A template entry as a physical move. -/
def decodeEntry (e : Entry) : Position 3 × PhysicalTile :=
  (cellPos e.cell, inventoryTileAt e.row)

/-- The unit step of a direction on integer cells. -/
def cellStep (d : Direction 3) : Cell :=
  if d.axis = 0 then (d.sign.coefficient, 0, 0)
  else if d.axis = 1 then (0, d.sign.coefficient, 0)
  else (0, 0, d.sign.coefficient)

/-- The neighbour of a cell. -/
def cellNbr (c : Cell) (d : Direction 3) : Cell :=
  (c.1 + (cellStep d).1, c.2.1 + (cellStep d).2.1, c.2.2 + (cellStep d).2.2)

/-- The direction from a cell to a neighbouring cell (`xp` if none). -/
def cellDir (c c' : Cell) : Direction 3 :=
  ((directions 3).find? fun d => decide (cellNbr c d = c')).getD xp

/-- **Kernel route check.**  At every step the next cell is a neighbour, is not
occupied, and is the unique receiver (as a stock row) of the current tile's
face towards it; every other face of the current tile either faces an
occupied cell or has no receiver in the whole stock.  Placed cells join the
occupied list. -/
def rawRouteCheck : List Cell → List Entry → Bool
  | _, [] => true
  | _, [_] => true
  | occupied, current :: next :: rest =>
      decide (cellNbr current.cell (cellDir current.cell next.cell) = next.cell) &&
      decide (next.cell ∉ occupied) &&
      decide (receiverIndices (inventoryTileAt current.row)
        (cellDir current.cell next.cell) = #[next.row]) &&
      ((directions 3).all fun d => decide (d = cellDir current.cell next.cell) ||
        decide (cellNbr current.cell d ∈ occupied) ||
        decide (receiverIndices (inventoryTileAt current.row) d = #[])) &&
      rawRouteCheck (current.cell :: occupied) (next :: rest)

end Tile.Construction.Return.Generated


