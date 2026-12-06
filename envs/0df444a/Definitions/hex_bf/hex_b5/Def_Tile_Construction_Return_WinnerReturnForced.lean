-- Prove2me | Definitions.hex_bf.hex_b5.Def_Tile_Construction_Return_WinnerReturnForced
-- name    : Tile_Construction_Return_WinnerReturnForced
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:50:09.271999+00:00
-- url     : https://prove2.me/theorems/bfb5500c-0546-4b0a-8f8e-247f671d6ed1
-- title:
--   Tile.Construction.Return.WinnerReturnForced
-- statement:
--   The winner return RET is physically forced.
--
--   Definition layer of module `Tile.Construction.Return.WinnerReturnForced` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/WinnerReturnForced.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_ff.hex_c4.Def_Tile_Construction_Return_Stock
import Definitions.hex_f9.hex_c4.Def_Tile_Geometry_Segments
import Aesop.Search.Queue
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

/-- Translate a cell by a vector. -/
def addCell (v c : Cell) : Cell := (v.1 + c.1, v.2.1 + c.2.1, v.2.2 + c.2.2)

/-- Translate a template entry by a vector (the stock row is kept). -/
def atE (v : Cell) (e : Entry) : Entry := (v.1 + e.1, v.2.1 + e.2.1, v.2.2 + e.2.2.1, e.2.2.2)

/-- Translate a template. -/
def atL (v : Cell) (L : List Entry) : List Entry := L.map (atE v)

/-- The bit anchor `a_i` of route A (on the row `17 m` of the terminal pass). -/
def aAnchor (m : ℕ) (i : ℤ) : Cell := (32 * i, 17 * (m : ℤ), 0)

/-- The row anchor `b_g` of route B. -/
def bAnchor (g : ℤ) : Cell := (0, 17 * g, 0)

/-- One period of route A in the frame of its anchor `a_i`: ACONT from the fork
of `a_(i+1)`, then AIN and the fork of `a_i`. -/
def aPeriod : List Entry := acontT ++ ainFork

/-- One period of route B in the frame of its anchor `b_g`. -/
def bPeriod : List Entry := bcontT ++ binFork

/-- The periods of route A at the anchors `a_(k-1), …, a_0`, in walking order. -/
def aTail (m : ℕ) : ℕ → List Entry
  | 0 => []
  | i + 1 => atL (aAnchor m i) aPeriod ++ aTail m i

/-- The periods of route B at the anchors `b_(k-1), …, b_0`, in walking order. -/
def bTail : ℕ → List Entry
  | 0 => []
  | g + 1 => atL (bAnchor g) bPeriod ++ bTail g

/-- **The winner return** with `n + 1` bit anchors and `m + 1` row anchors, in
walking order: RET_START and the first AIN/fork at `a_n`, the A periods, ASTOP
with the first BIN/fork at `a_0 = b_m`, the B periods, BSTOP at `b_0`. -/
def walk (n m : ℕ) : List Entry :=
  atL (aAnchor m n) (startT ++ ainFork) ++ aTail m n ++ atL (bAnchor m) (astopT ++ binFork) ++
    bTail m ++ bstopT

/-- The first tile of RET_START (at `a_n + (49, 39, 1)`). -/
def startHead : Entry := startT.headD (0, 0, 0, 0)

open Tile.Geometry.Segments (polyline)

/-- RET_START: the climb `z = 1 … 12` above the claim, south to `y = 8`, west to `x = 0`. -/
def startCorners : List Cell := [(49, 39, 1), (49, 39, 12), (49, 8, 12), (0, 8, 12)]

/-- AIN and the fork `F_A`. -/
def ainCorners : List Cell := [(-1, 8, 12), (-2, 8, 12), (-2, 8, 5), (-1, 8, 5)]

/-- ACONT from the fork of `a_(i+1)` to `a_i + (0, 8, 12)`. -/
def acontCorners : List Cell := [(31, 8, 4), (2, 8, 4), (2, 8, 5), (0, 8, 5), (0, 8, 12)]

/-- ASTOP from `s_A` to `(-2, 3, 12)`. -/
def astopCorners : List Cell := [(-1, 8, 6), (-1, 7, 6), (-2, 7, 6), (-2, 3, 6), (-2, 3, 12)]

/-- BIN and the fork `F_B`. -/
def binCorners : List Cell :=
  [(-2, 2, 12), (-2, 2, 11), (1, 2, 11), (1, 4, 11), (1, 4, 1), (0, 4, 1), (0, 4, -1)]

/-- BCONT from the fork of `b_(g+1)` to `b_g + (-2, 3, 12)`. -/
def bcontCorners : List Cell := [(0, 20, -1), (0, 17, -1), (-2, 17, -1), (-2, 3, -1), (-2, 3, 12)]

/-- BSTOP from `s_B` to `KONN = (-2, -4, 12)`. -/
def bstopCorners : List Cell :=
  [(-1, 4, -1), (-1, 5, -1), (1, 5, -1), (1, 5, 3), (-1, 5, 3), (-1, 2, 3), (-2, 2, 3),
    (-2, -4, 3), (-2, -4, 12)]

/-- The stock rows of RET_START: the claim's `+z` neighbour (row `1`), the climb
(rows `51 … 60`), the south run (rows `109 … 139`), the west run (rows `246 … 294`) and the end
cell (row `296`). -/
def startRows : List ℕ :=
  [1] ++ List.range' 51 10 ++ List.range' 109 31 ++ List.range' 246 49 ++ [296]

/-- `s_A`, read at a bit anchor: occupied at every `a_i` with `i ≥ 1`. -/
def saCell : Cell := (-1, 8, 6)

/-- `c_A`, read at a bit anchor: occupied at `a_0`. -/
def caCell : Cell := (-1, 8, 4)

/-- `s_B`, read at a row anchor: occupied at every `b_g` with `g ≥ 1`. -/
def sbCell : Cell := (-1, 4, -1)

/-- `c_B`, read at a row anchor: occupied at `b_0`. -/
def cbCell : Cell := (0, 3, -1)

/-- `s_A` of `a_(i+1)` in the frame of `a_i`. -/
def saNext : Cell := (31, 8, 6)

/-- `s_B` of `b_(g+1)` in the frame of `b_g`. -/
def sbNext : Cell := (-1, 21, -1)

/-- The fork `F_A` of a bit anchor. -/
def forkA : Cell := (-1, 8, 5)

/-- The fork `F_B` of a row anchor. -/
def forkB : Cell := (0, 4, -1)

/-- Copies of a cell template at the anchors `a_(k-1), …, a_0`. -/
def famA (m : ℕ) (T : List Cell) : ℕ → List Cell
  | 0 => []
  | i + 1 => T.map (addCell (aAnchor m i)) ++ famA m T i

/-- Copies of a cell template at the anchors `b_(k-1), …, b_0`. -/
def famB (T : List Cell) : ℕ → List Cell
  | 0 => []
  | g + 1 => T.map (addCell (bAnchor g)) ++ famB T g

/-- The route-A blockers: the claim, `s_A` at `a_1 … a_n`, `c_A` at `a_0`. -/
def blockersA (n m : ℕ) : List Cell :=
  addCell (aAnchor m n) claimEntry.cell :: (famA m [saNext] n ++ [addCell (aAnchor m 0) caCell])

/-- The route-B blockers: `s_B` at `b_1 … b_m`, `c_B` at `b_0`. -/
def blockersB (m : ℕ) : List Cell := famB [sbNext] m ++ [cbCell]

/-- **The cells the walk needs occupied**: the claim and every reader of the two
rulers. -/
def blockers (n m : ℕ) : List Cell := blockersA n m ++ blockersB m

/-- **Kernel separation check, route A.**  No cell of `L1` at the anchor `a_a`
meets a cell of `L2` at the anchor `a_b` whenever `bad (b - a)` holds. -/
def sepA (bad : ℤ → Bool) (L1 L2 : List Cell) : Bool :=
  L1.all fun p => L2.all fun q =>
    !(decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) &&
      decide ((p.1 - q.1) % 32 = 0) && bad ((p.1 - q.1) / 32))

/-- **Kernel separation check, route B** (pitch `17` along `y`). -/
def sepB (bad : ℤ → Bool) (L1 L2 : List Cell) : Bool :=
  L1.all fun p => L2.all fun q =>
    !(decide (p.1 = q.1) && decide (p.2.2 = q.2.2) &&
      decide ((p.2.1 - q.2.1) % 17 = 0) && bad ((p.2.1 - q.2.1) / 17))

/-- A cell of route A: a template cell at an anchor `a_i` with `O i`. -/
def InA (m : ℕ) (T : List Cell) (O : ℤ → Prop) (c : Cell) : Prop :=
  ∃ a, O a ∧ ∃ x ∈ T, c = addCell (aAnchor m a) x

/-- A cell of route B: a template cell at an anchor `b_g` with `O g`. -/
def InB (T : List Cell) (O : ℤ → Prop) (c : Cell) : Prop :=
  ∃ a, O a ∧ ∃ x ∈ T, c = addCell (bAnchor a) x

/-- Template cells, for the separation checks. -/
def hCells : List Cell := (startT ++ ainFork).map Entry.cell

def aPCells : List Cell := aPeriod.map Entry.cell

def astopCells : List Cell := astopT.map Entry.cell

def binCells : List Cell := binFork.map Entry.cell

def bPCells : List Cell := bPeriod.map Entry.cell

def bstopCells : List Cell := bstopT.map Entry.cell

/-- The claim cell in the frame of `a_n`. -/
def claimCell : Cell := claimEntry.cell

/-- The template cells by rule. -/
def hCellsR : List Cell := polyline startCorners ++ polyline ainCorners

def aPCellsR : List Cell := polyline acontCorners ++ polyline ainCorners

def astopCellsR : List Cell := polyline astopCorners

def binCellsR : List Cell := polyline binCorners

def bPCellsR : List Cell := polyline bcontCorners ++ polyline binCorners

def bstopCellsR : List Cell := polyline bstopCorners

/-- The C' entry cell. -/
def cprimeCellR : Cell := (-3, -4, 12)

/-- The claim cell, by rule. -/
def claimCellR : Cell := (49, 39, 0)

/-- Route-A cells of the walk: RET_START and the first fork, the A periods, ASTOP. -/
def cellsWA (n m : ℕ) : List Cell :=
  hCells.map (addCell (aAnchor m n)) ++ famA m aPCells n ++ astopCells.map (addCell (aAnchor m 0))

/-- Route-B cells of the walk and the C' entry. -/
def cellsWB (m : ℕ) : List Cell :=
  binCells.map (addCell (bAnchor m)) ++ famB bPCells m ++ bstopCells ++ [cprimeIn.cell]

/-- The moves of a template list. -/
def mv (L : List Entry) : List (Position 3 × PhysicalTile) := L.map decodeEntry

/-- The cells of a list of moves. -/
def cellsOf (r : List (Position 3 × PhysicalTile)) : Finset (Position 3) :=
  (r.map Prod.fst).toFinset

/-- The remaining route is vacant of the occupied set and has distinct cells. -/
def Fresh (occ : Finset (Position 3)) (r : List (Position 3 × PhysicalTile)) : Prop :=
  (r.map Prod.fst).Nodup ∧ ∀ x ∈ r, x.1 ∉ occ

/-- The exit of an A piece: the next ACONT (`final = false`) or ASTOP. -/
def aExit (final : Bool) : Entry := if final then aStopExit else aContExit

/-- The exit of a B piece: the next BCONT (`final = false`) or BSTOP. -/
def bExit (final : Bool) : Entry := if final then bStopExit else bContExit

/-- The reader an A fork needs occupied: `s_A` to continue, `c_A` to stop. -/
def aReader (final : Bool) : Cell := if final then caCell else saCell

/-- The reader a B fork needs occupied: `s_B` to continue, `c_B` to stop. -/
def bReader (final : Bool) : Cell := if final then cbCell else sbCell

/-- The fork of `a_(i+1)` in the frame of `a_i`: producer of an ACONT chain. -/
def forkAPrev : Cell := (31, 8, 5)

/-- The fork of `b_(g+1)` in the frame of `b_g`: producer of a BCONT chain. -/
def forkBPrev : Cell := (0, 21, -1)

/-- The route from the first B period at `b_(g-1)` to the C' entry. -/
def RB (g : ℕ) : List (Position 3 × PhysicalTile) := mv (bTail g ++ bstopT) ++
    [decodeEntry cprimeIn]

/-- The route from ASTOP to the C' entry. -/
def RM (m : ℕ) : List (Position 3 × PhysicalTile) := mv (atL (bAnchor m) (astopT ++ binFork)) ++
    RB m

/-- The route from the A period at `a_(i-1)` to the C' entry. -/
def RA (m i : ℕ) : List (Position 3 × PhysicalTile) := mv (aTail m i) ++ RM m

/-- The occupied set of the cut: the blocker cells. -/
def blockerSet (n m : ℕ) : Finset (Position 3) := ((blockers n m).map cellPos).toFinset

end Tile.Construction.Return.WinnerReturnForced


