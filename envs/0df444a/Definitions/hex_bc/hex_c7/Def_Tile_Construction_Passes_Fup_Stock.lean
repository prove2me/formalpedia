-- Prove2me | Definitions.hex_bc.hex_c7.Def_Tile_Construction_Passes_Fup_Stock
-- name    : Tile_Construction_Passes_Fup_Stock
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:25:38.91542+00:00
-- url     : https://prove2.me/theorems/bcc7f9a5-0d00-4e1b-920a-4aa7470253df
-- title:
--   Tile.Construction.Passes.Fup.Stock
-- statement:
--   The FUP stock: receiver index and integer route checks.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.Stock` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/Stock.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_b8.hex_bc.Def_Tile_Construction_Passes_Fup_StockBase
import Definitions.hex_e4.hex_4a.Def_Tile_Checker_RowBuckets
import Definitions.hex_7e.hex_cc.Def_Tile_Checker_FinitePortIndexRows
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

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- The receiver buckets of the `xm` faces, by code, computed from the stock rows. -/
def portXmRows : Array (Array Nat) := bucketsOf (directionCodes xm).toArray (labelCount + 1)

/-- The receiver buckets of the `xp` faces, by code, computed from the stock rows. -/
def portXpRows : Array (Array Nat) := bucketsOf (directionCodes xp).toArray (labelCount + 1)

/-- The receiver buckets of the `ym` faces, by code, computed from the stock rows. -/
def portYmRows : Array (Array Nat) := bucketsOf (directionCodes ym).toArray (labelCount + 1)

/-- The receiver buckets of the `yp` faces, by code, computed from the stock rows. -/
def portYpRows : Array (Array Nat) := bucketsOf (directionCodes yp).toArray (labelCount + 1)

/-- The receiver buckets of the `zm` faces, by code, computed from the stock rows. -/
def portZmRows : Array (Array Nat) := bucketsOf (directionCodes zm).toArray (labelCount + 1)

/-- The receiver buckets of the `zp` faces, by code, computed from the stock rows. -/
def portZpRows : Array (Array Nat) := bucketsOf (directionCodes zp).toArray (labelCount + 1)

/-- The receiver buckets of one direction. -/
def directionRows (d : Direction 3) : Array (Array Nat) :=
  if d = xm then portXmRows else if d = xp then portXpRows else
  if d = ym then portYmRows else if d = yp then portYpRows else
  if d = zm then portZmRows else portZpRows

/-- The receiver fibre of a port key: the stock tiles whose face in the key's
direction carries the key's port. -/
def portFiber (key : PortKey 3 Label) : Finset PhysicalTile :=
  rowBucketFiber inventoryTileAt faceCode (directionRows key.1) key.2

/-- The receiver index of the FUP stock. -/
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

end Tile.Construction.Passes.Fup.PieceGenerated


