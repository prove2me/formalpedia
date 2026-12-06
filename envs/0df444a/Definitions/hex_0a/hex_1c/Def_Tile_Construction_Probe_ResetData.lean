-- Prove2me | Definitions.hex_0a.hex_1c.Def_Tile_Construction_Probe_ResetData
-- name    : Tile_Construction_Probe_ResetData
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T02:25:52.979278+00:00
-- url     : https://prove2.me/theorems/0a1cf0b6-597f-4253-a267-3edf641e100d
-- title:
--   Tile.Construction.Probe.ResetData
-- statement:
--   The PROBE6 row-to-row reset: pieces and kernel checks.
--
--   Definition layer of module `Tile.Construction.Probe.ResetData` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/ResetData.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_04.hex_9e.Def_Tile_Construction_Chain_Data
import Definitions.hex_dc.hex_3e.Def_Tile_Construction_Prefix_ReaderProbeReset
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

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

/-- The column piece at a station, in its frame: the lower path (first column
if `s`), the west chain, the middle fork. -/
def colT (p : Parity) (s : Bool) : List Entry :=
  (if s then resetLowerFirst p else resetLowerMid p) ++ resetWest p ++ resetMfork p

/-- The first entry of a column piece (at `(31, 8, 4)`). -/
def colHead (p : Parity) (s : Bool) : Entry := (colT p s).headD (0, 0, 0, 0)

/-- The first entry of the head path (at `(-1, 8, 6)`). -/
def headHead (p : Parity) : Entry := (resetHead p).headD (0, 0, 0, 0)

/-- The next row's LU, in the frame of the first station: the LU of
`pInitial` at the flipped parity, one generation (`+17`) above `(-1, 1, 1)`. -/
def nextLu (p : Parity) : Entry := (-1, 18, 1, pLu p.flip pInitial)

/-- The exit of a column piece: the next column's lower path one pitch west,
or, after the westmost column, the head path. -/
def colExit (p : Parity) (final : Bool) : Entry :=
  if final then headHead p else atE (col (-1)) (colHead p false)

/-- The guard a column piece reads at the fork it ends on: the guide cell of
the next station (`(-1, 8, 6)` = `(31, 8, 6)` one pitch west), or after the
westmost column the head guard `(-1, 8, 4)` of the first station. -/
def colGuard (final : Bool) : Cell := if final then (-1, 8, 4) else (-1, 8, 6)

/-- The fork a column piece starts from (tail fork or previous middle fork). -/
def colFork : Cell := (31, 8, 5)

/-- The cells of a column piece: its lower path, the west chain and the middle fork. -/
def colCells (s : Bool) : List Cell :=
  (Tile.Construction.Prefix.Stitch.points (if s then .lowerFirst else .lowerMiddle)).map
      (resetShift 31) ++
    (Tile.Construction.Prefix.Stitch.points .west).map (resetShift 31) ++ [(-1, 8, 5)]

/-- The exit of a column piece: the head path's first cell, or the next column's first cell. -/
def colExitCell (final : Bool) : Cell := if final then (-1, 8, 6) else (-1, 8, 4)

/-- The cells of the head path and its exit. -/
def headCells (p : Parity) : List Cell := (resetHead p ++ [nextLu p]).map Entry.cell

end Tile.Construction.Probe.Reset


