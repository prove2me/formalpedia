-- Prove2me | Definitions.hex_6c.hex_e7.Def_Tile_Construction_Passes_Tdn_KSep
-- name    : Tile_Construction_Passes_Tdn_KSep
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:39:33.665544+00:00
-- url     : https://prove2.me/theorems/6ce79029-4c80-4b3f-aead-5544fc4c1d7f
-- title:
--   Tile.Construction.Passes.Tdn.KSep
-- statement:
--   Consecutive TDN passes are disjoint (Gate 5, the TDN chain).
--
--   Definition layer of module `Tile.Construction.Passes.Tdn.KSep` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/KSep.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_0e.hex_c4.Def_Tile_Construction_Passes_Tdn_KCells
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.KSep

open Tile.Geometry

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Geometry.Segments (pieceBoxes Covers InReg BoxIn region_of_covers ClipApart)

/-- The pieces of a pass. -/
inductive Kind
  | st (b : Bool)
  | pre
  | segE
  | segW
  | head
  deriving DecidableEq

def kinds : List Kind := [.st false, .st true, .pre, .segE, .segW, .head]

/-- The cells a pass places, per piece. -/
def kCells (p : Bool) : Kind → List Cell
  | .st b => stationCells p b
  | .pre => prefixCells p
  | .segE => segCells p true
  | .segW => segCells p false
  | .head => headCells p

/-- The cells a pass needs vacant at its entry, per piece. -/
def vCells (p : Bool) : Kind → List Cell
  | .st b => stationCells p b
  | .pre => prefixCells p ++ [((31 : ℤ), (8 : ℤ), (4 : ℤ))]
  | .segE => segCells p true
  | .segW => segCells p false
  | .head => headCells p ++ [((-1 : ℤ), (18 : ℤ), (-6 : ℤ))]

/-- The slots of a piece, row length `n`. -/
def slotOK (n k : ℕ) : Kind → Prop
  | .st _ => k ≤ n
  | .pre => k = 0
  | .segE => k = 0
  | .segW => 1 ≤ k ∧ k ≤ n
  | .head => k = n

/-- The slot class: `0` at slot `0`, `1` on `0..n`, `2` on `1..n`, `3` at slot `n`. -/
def cls : Kind → ℕ
  | .st _ => 1
  | .pre => 0
  | .segE => 0
  | .segW => 2
  | .head => 3

/-- The slot differences `Δ = k - k'` two pieces can have. -/
def canDiff (κ κ' : Kind) (Δ : ℤ) : Bool :=
  (match cls κ, cls κ' with
    | 0, 0 => Δ == 0
    | 0, 2 => decide (Δ ≤ -1)
    | 0, _ => decide (Δ ≤ 0)
    | 2, 0 => decide (1 ≤ Δ)
    | _, 0 => decide (0 ≤ Δ)
    | 3, 3 => Δ == 0
    | 3, _ => decide (0 ≤ Δ)
    | _, 3 => decide (Δ ≤ 0)
    | _, _ => true) &&
  (match κ, κ' with
    | .st b, .st b' => b == b' || Δ != 0
    | _, _ => true)

/-- The segment boxes of the cells a pass places, per piece. -/
def kBoxes (p : Bool) : Kind → List (Cell × Cell)
  | .st b => pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.stationTurns p b)
  | .pre => pieceBoxes Tile.Construction.Passes.Tdn.KTables.Corners.prefixTurns
  | .segE => pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.segTurns true)
  | .segW => pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.segTurns false)
  | .head => pieceBoxes Tile.Construction.Passes.Tdn.KTables.Corners.headTurns

/-- The segment boxes of the cells a pass needs vacant, per piece. -/
def vBoxes (p : Bool) : Kind → List (Cell × Cell)
  | .st b => pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.stationTurns p b)
  | .pre => pieceBoxes Tile.Construction.Passes.Tdn.KTables.Corners.prefixTurns ++
      [(((31 : ℤ), (8 : ℤ), (4 : ℤ)), ((31 : ℤ), (8 : ℤ), (4 : ℤ)))]
  | .segE => pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.segTurns true)
  | .segW => pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.segTurns false)
  | .head => pieceBoxes Tile.Construction.Passes.Tdn.KTables.Corners.headTurns ++
      [(((-1 : ℤ), (18 : ℤ), (-6 : ℤ)), ((-1 : ℤ), (18 : ℤ), (-6 : ℤ)))]

/-- **The box-level separation of consecutive passes**: for both parities, every pair of
pieces and every slot difference they can have, the segment boxes are apart.  Each case compares
every box with the other side's hull and then only the boxes near the contact pairwise (about
1k pair tests over all 140 cases, against about 60k for all box pairs). -/
def SepBoxOK : Prop :=
  ∀ p ∈ [false, true], ∀ κ ∈ kinds, ∀ κ' ∈ kinds, ∀ Δ ∈ ([-1, 0, 1] : List ℤ),
    canDiff κ κ' Δ = true → ClipApart (kBoxes p κ) (vBoxes (!p) κ') (32 * Δ) 17 (-7)

instance : Decidable SepBoxOK := by
  unfold SepBoxOK
  infer_instance

/-- Template extents. -/
def boundsOK (l : List Cell) : Bool :=
  l.all fun c => decide (-3 ≤ c.1 ∧ c.1 ≤ 32 ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 25)

end Tile.Construction.Passes.Tdn.KSep

namespace Tile.Construction.Passes.Tdn.Chain

open Tile.Geometry

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero stationRunCells segRunCells fullCells)

open Tile.Construction.Passes.Tdn.KSep

/-- The station bit of a slot: the station of the row `b :: w` at slot `k` (the one with `k`
symbols after it) reads bit `c`, i.e. bit `|w| - k` of the row is `c`. -/
def BitAt (b : Bool) (w : List Bool) (k : ℕ) (c : Bool) : Prop :=
  k ≤ w.length ∧ (b :: w).getD (w.length - k) false = c

/-- A piece at a slot, with the slot's bit for a station. -/
def PieceAt (b : Bool) (w : List Bool) (κ : Kind) (k : ℕ) : Prop :=
  slotOK w.length k κ ∧ ∀ c, κ = .st c → BitAt b w k c

end Tile.Construction.Passes.Tdn.Chain


