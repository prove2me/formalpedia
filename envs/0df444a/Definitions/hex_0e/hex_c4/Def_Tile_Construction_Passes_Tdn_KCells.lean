-- Prove2me | Definitions.hex_0e.hex_c4.Def_Tile_Construction_Passes_Tdn_KCells
-- name    : Tile_Construction_Passes_Tdn_KCells
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:34:44.251497+00:00
-- url     : https://prove2.me/theorems/0ec4384c-c04f-4b19-b415-822482a75a5f
-- title:
--   Tile.Construction.Passes.Tdn.KCells
-- statement:
--   The `TDN.k` passes by position only: cells, frames and the position schedule.
--
--   Definition layer of module `Tile.Construction.Passes.Tdn.KCells` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/KCells.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_a8.hex_ba.Def_Tile_Geometry_Position
import Definitions.hex_77.hex_a3.Def_Tile_Construction_Passes_Tdn_TDNKCellsGenerated
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Tile.Geometry

namespace Tile.Construction.Passes.Tdn.TDNPieceGenerated

/-- A lattice cell as an integer triple. -/
abbrev Cell := ℤ × ℤ × ℤ

/-- The lattice position with coordinates `x`, `y`, `z`. -/
def pos (x y z : ℤ) : Position 3 := ![x, y, z]

/-- The lattice position of a cell. -/
def cellPos (c : Cell) : Position 3 := pos c.1 c.2.1 c.2.2

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

end Tile.Construction.Passes.Tdn.TDNPieceGenerated

namespace Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)

open Tile.Construction.Passes.Tdn.TDNKGenerated

open Tile.Geometry.Segments (polyline polyFrom pieceBoxes Covers covers_polyline InReg BoxIn InBox region_of_covers PointOff axisSegment)

def stationCells (p b : Bool) : List Cell :=
  match p, b with
  | false, false => cellsEStationB0
  | false, true => cellsEStationB1
  | true, false => cellsOStationB0
  | true, true => cellsOStationB1

def prefixCells (p : Bool) : List Cell := if p then cellsOPrefix else cellsEPrefix

def segCells (p east : Bool) : List Cell :=
  match p, east with
  | false, false => cellsESegWest
  | false, true => cellsESegEast
  | true, false => cellsOSegWest
  | true, true => cellsOSegEast

def headCells (p : Bool) : List Cell := if p then cellsOHead else cellsEHead

namespace Corners

/-- The start row of the store column of read bit `b`. -/
def startY (b : Bool) : ℤ := if b then 3 else -1

/-- The store row of bit `b`. -/
def storeY (b : Bool) : ℤ := if b then 16 else 18

/-- The column of the store at parity `p`. -/
def storeX (p : Bool) : ℤ := if p then -1 else 0

/-- The guide from the return column's foot to the fork at `(31, 1, 0)`. -/
def guideTail : List Cell :=
  [(12, 1, 0), (12, 6, 0), (12, 6, 7), (31, 6, 7), (31, 9, 7), (31, 9, 6), (31, 7, 6),
   (26, 7, 6), (26, 7, 0), (26, 1, 0), (31, 1, 0)]

/-- The turning points of the station of parity `p` and read bit `b`. -/
def stationTurns (p b : Bool) : List Cell :=
  let x₀ := storeX p
  let ys := startY b
  let top := storeY b + 1
  let r : ℤ := if b then 2 else 0
  ([(-1, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0), (2, r, 0), (1, r, 0), (1, ys, 0),
    (x₀, ys, 0), (x₀, ys, 2), (x₀, 13, 2), (x₀, 13, -5), (x₀, top, -5)] : List Cell) ++
  (if p then
    ([(-1, top, -6), (2, top, -6), (2, top, -7), (4, top, -7), (4, top, -4), (4, 20, -4),
      (5, 20, -4), (5, 12, -4), (5, 12, 3), (5, 1, 3), (5, 1, 0)] : List Cell)
  else
    ([(2, top, -5), (2, top, -7), (3, top, -7)] : List Cell) ++
      (if b then ([(3, 19, -7)] : List Cell) else []) ++
      ([(3, 19, -4), (3, 12, -4), (3, 12, 3), (3, 1, 3), (3, 1, 0)] : List Cell)) ++
  guideTail

/-- The turning points of the reset tail. -/
def prefixTurns : List Cell := [(31, 2, 0), (31, 2, 5), (32, 2, 5), (32, 8, 5), (31, 8, 5)]

/-- The turning points of the return segment (`east`: the first segment). -/
def segTurns (east : Bool) : List Cell :=
  let y : ℤ := if east then 18 else 19
  let za : ℤ := if east then -6 else -7
  let xb : ℤ := if east then 32 else 31
  [(31, 8, 4), (31, 9, 4), (30, 9, 4), (30, 9, 9), (30, 13, 9), (30, 13, 2), (30, y, 2),
   (30, y, za), (xb, y, za), (xb, y, -8), (30, y, -8), (30, 12, -8), (30, 12, -1),
   (30, 8, -1), (30, 8, 5), (-1, 8, 5)]

/-- The turning points of the head. -/
def headTurns : List Cell :=
  [(-1, 8, 6), (-3, 8, 6), (-3, 8, 11), (-3, 13, 11), (-3, 13, 4), (-3, 24, 4), (-3, 24, -3),
   (-3, 25, -3), (1, 25, -3), (1, 25, -8), (-1, 25, -8), (-1, 18, -8), (-1, 18, -7)]

end Corners

theorem stationCells_poly (p b : Bool) : stationCells p b = polyline (Rule.stationTurns p b) := by
  cases p <;> cases b <;> rfl

theorem prefixCells_poly (p : Bool) : prefixCells p = polyline Rule.prefixTurns := by
  cases p <;> rfl

theorem segCells_poly (p east : Bool) : segCells p east = polyline (Rule.segTurns east) := by
  cases p <;> cases east <;> rfl

theorem headCells_poly (p : Bool) : headCells p = polyline Rule.headTurns := by
  cases p <;> rfl

theorem stationCells_covers (p b : Bool) :
    Covers (stationCells p b) (pieceBoxes (Rule.stationTurns p b)) := by
  rw [stationCells_poly]; exact covers_polyline _

theorem prefixCells_covers (p : Bool) : Covers (prefixCells p) (pieceBoxes Rule.prefixTurns) := by
  rw [prefixCells_poly]; exact covers_polyline _

theorem segCells_covers (p east : Bool) :
    Covers (segCells p east) (pieceBoxes (Rule.segTurns east)) := by
  rw [segCells_poly]; exact covers_polyline _

theorem headCells_covers (p : Bool) : Covers (headCells p) (pieceBoxes Rule.headTurns) := by
  rw [headCells_poly]; exact covers_polyline _

theorem stationCells_extent : ∀ (p b : Bool),
    ∀ c ∈ stationCells p b, -1 ≤ c.1 ∧ c.1 ≤ 31 := by
  intro p b c hc
  have h := region_of_covers (stationCells_covers p b) (x0 := -1) (x1 := 31) (y0 := -1000)
    (y1 := 1000) (z0 := -1000) (z1 := 1000) (by cases p <;> cases b <;> decide +kernel) c hc
  unfold InReg at h
  omega

/-- The `x = -1` face test of a segment box (`stationCells_lo_face`). -/
def LoFaceBox (bx : Cell × Cell) : Prop :=
  max bx.1.1 bx.2.1 < -1 ∨ -1 < min bx.1.1 bx.2.1 ∨
    (max bx.1.2.2 bx.2.2.2 ≤ 2 ∧ ¬ InBox bx.1 bx.2 ((-1 : ℤ), (1 : ℤ), (0 : ℤ))) ∨
    13 ≤ min bx.1.2.1 bx.2.2.1

instance (bx : Cell × Cell) : Decidable (LoFaceBox bx) := by
  unfold LoFaceBox
  infer_instance

/-- The `x = 31` face test of a segment box (`stationCells_hi_face`). -/
def HiFaceBox (bx : Cell × Cell) : Prop :=
  max bx.1.1 bx.2.1 < 31 ∨ 31 < min bx.1.1 bx.2.1 ∨
    (min bx.1.2.1 bx.2.2.1 = 1 ∧ max bx.1.2.1 bx.2.2.1 = 1 ∧
      min bx.1.2.2 bx.2.2.2 = 0 ∧ max bx.1.2.2 bx.2.2.2 = 0) ∨
    (6 ≤ min bx.1.2.2 bx.2.2.2 ∧ max bx.1.2.1 bx.2.2.1 ≤ 9)

instance (bx : Cell × Cell) : Decidable (HiFaceBox bx) := by
  unfold HiFaceBox
  infer_instance

theorem segCells_x : ∀ (p east : Bool), ∀ c ∈ segCells p east, -1 ≤ c.1 ∧ c.1 ≤ 32 := by
  intro p east c hc
  have h := region_of_covers (segCells_covers p east) (x0 := -1) (x1 := 32) (y0 := -1000)
    (y1 := 1000) (z0 := -1000) (z1 := 1000) (by cases east <;> decide +kernel) c hc
  unfold InReg at h
  omega

theorem prefixCells_x : ∀ (p : Bool), ∀ c ∈ prefixCells p, 31 ≤ c.1 ∧ c.1 ≤ 32 := by
  intro p c hc
  have h := region_of_covers (prefixCells_covers p) (x0 := 31) (x1 := 32) (y0 := -1000)
    (y1 := 1000) (z0 := -1000) (z1 := 1000) (by decide +kernel) c hc
  unfold InReg at h
  omega

theorem headCells_x : ∀ (p : Bool), ∀ c ∈ headCells p, -3 ≤ c.1 ∧ c.1 ≤ 1 := by
  intro p c hc
  have h := region_of_covers (headCells_covers p) (x0 := -3) (x1 := 1) (y0 := -1000)
    (y1 := 1000) (z0 := -1000) (z1 := 1000) (by decide +kernel) c hc
  unfold InReg at h
  omega

end Tile.Construction.Passes.Tdn.KTables

namespace Tile.Construction.Passes.Tdn.KPass

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell cellPos)

open Tile.Construction.Passes.Tdn.KTables (stationCells prefixCells segCells headCells)

/-- A cell of the pass frame placed at base offset `u`. -/
def cAt (u : Position 3) (c : Cell) : Position 3 := Position.translate u (cellPos c)

/-- A cell of the station frame `k` pitches west. -/
def slot (c : Cell) (k : ℕ) : Cell := (c.1 - 32 * (k : ℤ), c.2.1, c.2.2)

@[simp] theorem slot_zero (c : Cell) : slot c 0 = c := by simp [slot]

/-- The station positions of a row read from its first symbol: the station with `k` symbols
left places its template at slot `k`. -/
def stationRunCells (p : Bool) (u : Position 3) : List Bool → List (Position 3)
  | [] => []
  | b :: w => (stationCells p b).map (fun c => cAt u (slot c w.length)) ++ stationRunCells p u w

/-- The return-segment positions of a row of `n + 1` stations: the east segment (state `true`)
first, the segment of the station with `k` symbols left at slot `n - k`. -/
def segRunCells (p : Bool) (u : Position 3) (n : ℕ) : Bool → List Bool → List (Position 3)
  | _, [] => []
  | s, _ :: w => (segCells p s).map (fun c => cAt u (slot c (n - w.length))) ++
      segRunCells p u n false w

/-- **The position schedule of the pass** over the row `b :: w` at base `u`: stations, prefix,
return segments, head (gate included), in placement order. -/
def fullCells (p b : Bool) (w : List Bool) (u : Position 3) : List (Position 3) :=
  stationRunCells p u (b :: w) ++ (prefixCells p).map (cAt u) ++
    segRunCells p u w.length true (b :: w) ++ (headCells p).map (fun c => cAt u (slot c w.length))

/-- the source analysis's placement of the `TDN.12` source frame into the Q6SER input-row
frame: base offset `(32 n, -17, 7)`, `n = |w|`. -/
def consumerBase (n : ℕ) : Position 3 :=
  Tile.Construction.Passes.Tdn.TDNPieceGenerated.pos (32 * (n : ℤ)) (-17) 7

end Tile.Construction.Passes.Tdn.KPass


