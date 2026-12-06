-- Prove2me | Definitions.hex_1c.hex_a0.Def_Tile_Construction_Passes_Fup_TemplateTables
-- name    : Tile_Construction_Passes_Fup_TemplateTables
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:41:52.81338+00:00
-- url     : https://prove2.me/theorems/1ca086a6-0468-401c-a7a2-66f602bb5ba2
-- title:
--   Tile.Construction.Passes.Fup.TemplateTables
-- statement:
--   The FUP pass-`0` route checks from the generator (structural).
--
--   Definition layer of module `Tile.Construction.Passes.Fup.TemplateTables` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/TemplateTables.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_44.hex_de.Def_Tile_Construction_Passes_Fup_Route_grp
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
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

namespace Tile.Construction.Passes.Fup.TemplateTables

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (directions)

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR TR LoR WR HR MoveR)

open Tile.Construction.Passes.Fup.TypedTables (rowOf entOf)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 luLab codeG bucketG)

/-- Typed tiles. -/
abbrev FTile := Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 FLab

/-- A typed tile at a cell. -/
abbrev Pl := Cell × FTile

/-- The table entry of a placement: its cell and the row of its tile. -/
def ent (x : Pl) : Entry := (x.1.1, x.1.2.1, x.1.2.2, rowOf x.2)

/-- A move, its cell shifted by `dx` in `x`, its labels by `g`. -/
def pl {α : Type} (dx : ℤ) (g : α → FLab)
    (m : Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 α) : Pl :=
  ((m.1 0 + dx, m.1 1, m.1 2), relabel g m.2)

/-- A placement shifted by `sx` in `x`. -/
def shP (sx : ℤ) (x : Pl) : Pl := ((x.1.1 + sx, x.1.2), x.2)

/-- The parity of a table (`false` is `e`). -/
def par (p : Bool) : Parity := if p then .odd else .even

/-- Station `b` of parity `p`. -/
def stationP (p : Parity) (b : Bool) : List Pl := (stationL p b b).map (pl 0 (stL p b))

/-- The return prefix (tail and tail fork), in the last station's frame. -/
def prefixP (p : Parity) : List Pl := (TR.map (pl (-31) (rtL p))).map (shP 31)

/-- A segment (lower path and west chain), in its station's frame. -/
def segP (p : Parity) (east : Bool) : List Pl := ((LoR east ++ WR).map (pl (-31) (rtL p))).map
    (shP 31)

/-- The head, in the westmost station's frame. -/
def headP (p : Parity) : List Pl := (HR.map (pl 1 (rtL p))).map (shP (-1))

/-- Every placed tile of `L` is a template tile. -/
def Tmpl (L : List Pl) : Prop := ∀ x ∈ L, faces x.2 ∈ templates0

/-- The label a producing face `d` hands on: received from `d.opposite`, not a launch, and carried
by the next tile on its face `d.opposite`. -/
def stepT (a b : Pl) (d : Direction 3) : Bool :=
  match a.2 d with
  | some γ => !isLaunch γ && decide (dirFL γ = d.opposite) && decide (b.2 d.opposite = some γ)
  | none => false

/-- **The walk of a route**: the cells and blockers of `rawRouteCheck`, the label handed on at every
step, and every other face blank or against an occupied cell.  Cells and labels only. -/
def walkT : List Cell → List Pl → Bool
  | _, [] => true
  | _, [_] => true
  | occupied, a :: b :: rest =>
      decide (cellNbr a.1 (cellDir a.1 b.1) = b.1) && decide (b.1 ∉ occupied) &&
      stepT a b (cellDir a.1 b.1) &&
      ((directions 3).all fun d => decide (d = cellDir a.1 b.1) ||
        decide (cellNbr a.1 d ∈ occupied) || (a.2 d).isNone) &&
      walkT (a.1 :: occupied) (b :: rest)

/-- The exit of a route: the first tile of the next piece `l`, at the cell `c`. -/
def exitOf (l : List Pl) (c : Cell) : List Pl := (l.head?.map fun x => (c, x.2)).toList

/-- A station and its exit: the next station's launch, or (final) the return prefix's first tile. -/
def stationRt (p b final : Bool) : List Pl :=
  stationP (par p) b ++
    if final then exitOf (prefixP (par p)) ((31 : ℤ), (2 : ℤ), (0 : ℤ))
    else exitOf (stationP (par p) false) ((31 : ℤ), (1 : ℤ), (1 : ℤ))

/-- The walk of a station. -/
def stationWalkB (p b final : Bool) : Bool :=
  walkT [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))] (stationRt p b final)

/-- A segment and its exit: the next segment's first tile one pitch west, or (final) the head's. -/
def segRt (p east final : Bool) : List Pl :=
  segP (par p) east ++
    if final then exitOf (headP (par p)) ((-1 : ℤ), (8 : ℤ), (6 : ℤ))
    else exitOf (segP (par p) false) ((-1 : ℤ), (8 : ℤ), (4 : ℤ))

/-- The walk of a segment. -/
def segWalkB (p east final : Bool) : Bool :=
  walkT [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
      if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
    (segRt p east final)

/-- The return prefix and its exit, the east segment's first tile. -/
def prefixRt (p : Bool) : List Pl :=
  prefixP (par p) ++ exitOf (segP (par p) true) ((31 : ℤ), (8 : ℤ), (4 : ℤ))

/-- The walk of the return prefix. -/
def prefixWalkB (p : Bool) : Bool :=
  walkT [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))] (prefixRt p)

/-- The walk of the head. -/
def headWalkB (p : Bool) : Bool := walkT [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headP (par p))

/-- The last step of the handoff, without receiver lookups. -/
def lastStepT (occupied : List Cell) (y : Pl) (c : Cell) : Bool :=
  decide (cellNbr y.1 (cellDir y.1 c) = c) && decide (c ∉ occupied) &&
    (directions 3).all fun d => decide (d = cellDir y.1 c) ||
      decide (cellNbr y.1 d ∈ occupied) || (y.2 d).isNone

/-- One step of `rawRouteCheckG`. -/
def stepPart (R : ℕ → Direction 3 → Array ℕ) (occupied : List Cell) (a b : Entry) : Bool :=
  decide (cellNbr a.cell (cellDir a.cell b.cell) = b.cell) && decide (b.cell ∉ occupied) &&
    decide (R a.row (cellDir a.cell b.cell) = #[b.row]) &&
    ((directions 3).all fun d => decide (d = cellDir a.cell b.cell) ||
      decide (cellNbr a.cell d ∈ occupied) || decide (R a.row d = #[]))

/-- The handoff facts: the last head tile steps to the next pass's LU cell on `zp`, its other faces
are blank or blocked, and its `zp` face carries the launch of its parity. -/
def handoffB (p : Bool) : Bool :=
  match (headP (par p)).getLast? with
  | some y =>
      lastStepT ((((headP (par p)).dropLast.map Prod.fst).reverse) ++
          [((-1 : ℤ), (8 : ℤ), (5 : ℤ))]) y
          ((-1 : ℤ), (18 : ℤ), (8 : ℤ)) &&
        decide (cellDir y.1 ((-1 : ℤ), (18 : ℤ), (8 : ℤ)) = zp) &&
        decide (y.2 zp = some (Sum.inr (par p, RouteKey.D, LR.launch) : FLab))
  | none => false

end Tile.Construction.Passes.Fup.TemplateTables


