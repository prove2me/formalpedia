-- Prove2me | Definitions.hex_ae.hex_d1.Def_Tile_Construction_Probe_RowChainData
-- name    : Tile_Construction_Probe_RowChainData
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T02:26:56.303546+00:00
-- url     : https://prove2.me/theorems/aed1c6ce-9141-46e6-af58-877c3d2a1afb
-- title:
--   Tile.Construction.Probe.RowChainData
-- statement:
--   Two probe rows: finite separation facts.
--
--   Definition layer of module `Tile.Construction.Probe.RowChainData` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/RowChainData.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_a9.hex_41.Def_Tile_Construction_Probe_RowReset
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

namespace Tile.Construction.Probe.RowChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.RowReset (posCell pgCells probeBoxes shapeBoxes)

open Tile.Checker.SegmentBoxes (Box Cover sepAllB shift shiftBox segBox)

/-- A cell one generation up. -/
def upCell (c : Cell) : Cell := (c.1, c.2.1 + 17, c.2.2)

/-- The cells of the PROBE6 geometry `g`, one generation up. -/
def upCells (g : ℕ) : List Cell := (pgCells g).map upCell

/-- The bit written by a station of geometry `g`: its cell `(2, 17, 0)`
(`nextReadGuard true`) is present. -/
def gOut (g : ℕ) : Bool := decide (((2, 17, 0) : Cell) ∈ pgCells g)

/-- Certified separation conditions for current geometry `g` and next geometry
`g'`: unequal columns are always separated; at the same column, separation is
certified for opposite parities (`g / 4 ≠ g' / 4`) when `g'` reads the bit
written by `g`. -/
def chainOK (g g' : ℕ) (d : ℤ) : Bool :=
  d != 0 || (g / 4 != g' / 4 && g' % 2 == (if gOut g then 1 else 0))

/-- The next row's final exit cell `(31, 2, 0) + (0, 17, 0)`. -/
def finalCell : Cell := (31, 19, 0)

/-- Boxes moved one generation up. -/
def upBoxes (S : List Box) : List Box := S.map fun s => shiftBox s (0, 17, 0)

end Tile.Construction.Probe.RowChain


