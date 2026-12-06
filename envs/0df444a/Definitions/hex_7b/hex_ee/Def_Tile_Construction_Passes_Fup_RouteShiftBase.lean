-- Prove2me | Definitions.hex_7b.hex_ee.Def_Tile_Construction_Passes_Fup_RouteShiftBase
-- name    : Tile_Construction_Passes_Fup_RouteShiftBase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:37:13.221493+00:00
-- url     : https://prove2.me/theorems/7beefd4e-39c5-4f2b-b938-c2640059053d
-- title:
--   Tile.Construction.Passes.Fup.RouteShiftBase
-- statement:
--   FUP route checks transport from pass `0` to every pass: the transport and the row condition.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.RouteShiftBase` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/RouteShiftBase.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c3.hex_17.Def_Tile_Construction_Passes_Fup_RouteTables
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
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

/-- `rawRouteCheck` with the receivers of a stock row as a parameter. -/
def rawRouteCheckG (R : ℕ → Direction 3 → Array ℕ) : List Cell → List Entry → Bool
  | _, [] => true
  | _, [_] => true
  | occupied, current :: next :: rest =>
      decide (cellNbr current.cell (cellDir current.cell next.cell) = next.cell) &&
      decide (next.cell ∉ occupied) &&
      decide (R current.row (cellDir current.cell next.cell) = #[next.row]) &&
      ((directions 3).all fun d => decide (d = cellDir current.cell next.cell) ||
        decide (cellNbr current.cell d ∈ occupied) ||
        decide (R current.row d = #[])) &&
      rawRouteCheckG R (current.cell :: occupied) (next :: rest)

/-- The receivers of a stock row in one direction. -/
def stockR (r : ℕ) (d : Direction 3) : Array ℕ := receiverIndices (inventoryTileAt r) d

/-- At a route tile `e` with blockers `occupied`: every face either faces a blocker or its
receivers at row `e.row + n` are those at `e.row` shifted by `n`. -/
def ShiftOKG (R : ℕ → Direction 3 → Array ℕ) (n : ℕ) (occupied : List Cell) (e : Entry) :
    Prop :=
  ∀ d, cellNbr e.cell d ∈ occupied ∨ R (e.row + n) d = (R e.row d).map (· + n)

/-- The receivers of stock row `r + n` in direction `d` are those of row `r` shifted by `n`. -/
def RowShiftDir (n r : ℕ) (d : Direction 3) : Prop :=
  stockR (r + n) d = (stockR r d).map (· + n)

/-- `ShiftOKG` at the stock. -/
def ShiftOK (n : ℕ) (occupied : List Cell) (e : Entry) : Prop := ShiftOKG stockR n occupied e

/-- The launch tile's `zm` face, the one designed exception to `RowShiftDir`. -/
def launchZmB (r : ℕ) (d : Direction 3) : Bool :=
  decide (d = zm) && (r == launchRow 0 false || r == launchRow 0 true)

/-- Every entry of a pass-`0` table that is not the last tile of its route, both parities. -/
def bodyEntries : List Entry :=
  stationTable 0 false false ++ stationTable 0 false true ++ segTable 0 false true ++
    segTable 0 false false ++ prefixTable 0 false ++ headBody 0 false ++
  stationTable 0 true false ++ stationTable 0 true true ++ segTable 0 true true ++
    segTable 0 true false ++ prefixTable 0 true ++ headBody 0 true

end Tile.Construction.Passes.Fup.RouteShift


