-- Prove2me | Definitions.hex_b0.hex_c7.Def_Tile_Construction_Prefix_ReaderTableData
-- name    : Tile_Construction_Prefix_ReaderTableData
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:19:24.13564+00:00
-- url     : https://prove2.me/theorems/b0c7185c-cc57-4de9-b285-c2fc586c014f
-- title:
--   Tile.Construction.Prefix.ReaderTableData
-- statement:
--   # Tables -/.
--
--   Definition layer of module `Tile.Construction.Prefix.ReaderTableData` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderTableData.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_87.hex_01.Def_Tile_Construction_Prefix_ReaderTemplates
import Definitions.hex_e6.hex_b3.Def_Tile_Construction_Passes_Driver
import Definitions.hex_cb.hex_ea.Def_Tile_Construction_Prefix_ReaderStock
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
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
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serTable

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.Q6serGen (QState qdelta qdone qpost qcls qcellOK readGuard nextReadGuard probeStore qorderOK)

open Tile.Construction.Prefix.ReaderWord (qrun)

/-- **A Q6SER station table**: the parity-dependent data of the pass. -/
structure Table where
  /-- The number of glue labels. -/
  N : ℕ
  /-- The stock. -/
  stock : Stock
  /-- The distinct station geometries. -/
  geom : ℕ → List (Position 3)
  /-- The geometry of the station read in state `s` with bit `b`. -/
  geoOf : QState → Bool → ℕ
  /-- The stock rows of the station read in state `s` with bit `b`. -/
  idx : QState → Bool → List ℕ
  /-- The LU row entered in a state. -/
  lu : QState → ℕ
  /-- The handoff row of a completed row (the first tile of the working reset). -/
  head : ℕ

namespace Table

variable (T : Table)

/-- The numeric station template. -/
def template (s : QState) (b : Bool) : List (Position 3 × ℕ) :=
  (T.geom (T.geoOf s b)).zip (T.idx s b)

/-- The physical tile of a stock row. -/
def tileOf (i : ℕ) : PhysicalTile 3 (Fin T.N) := T.stock.tileAt (N := T.N) i

/-- The physical station route read in state `s` with bit `b`. -/
def localMoves (s : QState) (b : Bool) : List (PhysicalMove 3 (Fin T.N)) :=
  (T.template s b).map (T.stock.decode (N := T.N))

/-- The LU tile entered in state `s`. -/
def luTile (s : QState) : PhysicalTile 3 (Fin T.N) := T.tileOf (T.lu s)

/-- The handoff tile of a completed row. -/
def headTile : PhysicalTile 3 (Fin T.N) := T.tileOf T.head

/-- The exit guard: at a nonfinal station the reset cell, at the final station
the next-LU cell. -/
def exitGuard (final : Bool) : Position 3 := if final then pos 31 1 1 else pos 31 2 0

/-- **The Q6SER pass of the table**, as a pass driver. -/
def driver : Driver 3 (Fin T.N) where
  State := QState
  step := fun s b => (qdelta s b).2
  shift := pos (-32) 0 0
  template := T.localMoves
  first := fun s _ => (pos (-1) 1 1, T.luTile s)
  exit := fun s b final =>
    if final then (pos 31 2 0, T.headTile) else (pos 31 1 1, T.luTile (qdelta s b).2)
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s b => qdone (qdelta s b).2

end Table

/-- The odd-parity tables of `Q6serGen`. -/
def oddTable : Table where
  N := Q6serGen.labelCount
  stock := Q6serGen.stock
  geom := Q6serGen.qgeom
  geoOf := Q6serGen.qgeoOf
  idx := Q6serGen.qidx
  lu := Q6serGen.qLu
  head := Q6serGen.qHead

end

end Tile.Construction.Prefix.Q6serTable


