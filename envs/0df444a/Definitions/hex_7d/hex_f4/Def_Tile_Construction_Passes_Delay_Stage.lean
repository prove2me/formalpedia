-- Prove2me | Definitions.hex_7d.hex_f4.Def_Tile_Construction_Passes_Delay_Stage
-- name    : Tile_Construction_Passes_Delay_Stage
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:35:51.180547+00:00
-- url     : https://prove2.me/theorems/7df432f4-ced6-4ec5-b2bb-acb75ad462b7
-- title:
--   Tile.Construction.Passes.Delay.Stage
-- statement:
--   The DELAY stage: `P(L)` forced passes ending at the `LAUNCH_R` gate.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.Stage` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/Stage.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
import Definitions.hex_0c.hex_58.Def_Tile_Construction_Passes_Delay_StageGeometry
import Init.Core
import Init.Data.List.Basic
import Init.Data.List.Lemmas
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
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StagePrefixBoundary

open Tile.Construction.Passes.Delay.StageBoxes

open Tile.Construction.Passes.Delay.StageNear

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey isOutPhase)

/-- The planar offset `(a, b, 0)`. -/
abbrev ofs (a b : ℤ) : Position 3 := pos a b 0

/-- The parity of generation `g` when generation `0` has parity `p0`. -/
def par (p0 : Parity) (g : ℕ) : Parity := if g % 2 = 0 then p0 else p0.flip

/-- The bit of row `g` read at `x`-index `k` (the station with `k` symbols after it). -/
def rowBit (w : List Bool) (g k : ℕ) : Bool := ((stageRow w g)[w.length - 1 - k]?).getD false

/-- Source rectangle used for far-offset separation. -/
abbrev Bounded := Tile.Construction.Passes.Delay.StageGeometry.Bounded

section Keys

open Tile.Construction.Passes.Delay.Word in
/-- The last pass of the stage: `p_{L-1}`. -/
def lastPass (w : List Bool) : ℕ := Tile.Construction.Passes.Delay.Transducer.phasePass
    (w.length - 1)

variable {w : List Bool}

end Keys

section Cells

variable (p0 : Parity) (w : List Bool)

/-- Station cells of generation `g`: the template of the station at `x`-index
`k` reads `rowBit g k` and writes `rowBit (g + 1) k`. -/
def StCell (g : ℕ) (c : Position 3) : Prop :=
  ∃ k < w.length, ∃ q ∈ geom (par p0 g) (rowBit w g k) (rowBit w (g + 1) k),
    c = Position.translate (ofs (-32 * k) (17 * g)) q

/-- Prefix cells of generation `g`. -/
def PreCell (g : ℕ) (c : Position 3) : Prop :=
  ∃ q ∈ prefixGeom (passKey w g), c = Position.translate (ofs (-32 * (0 : ℕ)) (17 * g)) q

/-- Segment cells of generation `g` (segment `i` at `x`-index `i`). -/
def SegCell (g : ℕ) (c : Position 3) : Prop :=
  ∃ i < w.length, ∃ q ∈ (if i = 0 then segGeomF else segGeomM),
    c = Position.translate (ofs (-32 * i) (17 * g)) q

/-- Head cells of generation `g` (at `x`-index `L - 1`). -/
def HeadCell (g : ℕ) (c : Position 3) : Prop :=
  ∃ q ∈ headGeom, c = Position.translate (ofs (-32 * (w.length - 1 : ℕ)) (17 * g)) q

/-- Gate-route cells of generation `g`. -/
def ZCell (g : ℕ) (c : Position 3) : Prop :=
  ∃ q ∈ zGeom (passKey w g), c = Position.translate (ofs (-32 * (0 : ℕ)) (17 * g)) q

/-- Route cells of generation `g`: prefix, segments and head before the last
pass, the gate route at the last pass. -/
def RouteCell (g : ℕ) (c : Position 3) : Prop :=
  (g < lastPass w ∧ (PreCell w g c ∨ SegCell w g c ∨ HeadCell w g c)) ∨
    (g = lastPass w ∧ ZCell w g c)

/-- All cells of generation `g`. -/
def RoundCell (g : ℕ) (c : Position 3) : Prop := StCell p0 w g c ∨ RouteCell w g c

end Cells

abbrev passState (w : List Bool) (g : Nat) : DState :=
  (run (passStart g) (stageRow w g)).2

section Apart

variable {p0 : Parity} {w : List Bool} {c : Position 3} {g g' : ℕ}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end Apart

end Tile.Construction.Passes.Delay.Stage


