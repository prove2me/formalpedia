-- Prove2me | Definitions.hex_77.hex_a3.Def_Tile_Construction_Passes_Tdn_TDNKCellsGenerated
-- name    : Tile_Construction_Passes_Tdn_TDNKCellsGenerated
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:28:54.919962+00:00
-- url     : https://prove2.me/theorems/77a38085-13d8-4e09-8242-c16f5c2fbb12
-- title:
--   Tile.Construction.Passes.Tdn.TDNKCellsGenerated
-- statement:
--   `TDN.1 .. TDN.12`: one cell template per parity and piece (Gate 5), as a rule.
--
--   Definition layer of module `Tile.Construction.Passes.Tdn.TDNKCellsGenerated` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/TDNKCellsGenerated.lean

/- GENERATED TDN CELL TEMPLATES. DO NOT EDIT BY HAND. -/

import Definitions.hex_f9.hex_c4.Def_Tile_Geometry_Segments
import Mathlib.Tactic

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.TDNKGenerated

namespace Rule

/-- A cell as an integer triple. -/
abbrev TCell := ℤ × ℤ × ℤ

open Tile.Geometry.Segments (polyline)

def startY (b : Bool) : ℤ := if b then 3 else -1

def storeY (b : Bool) : ℤ := if b then 16 else 18

def storeX (p : Bool) : ℤ := if p then -1 else 0

/-- The reset tail corners (`Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints`). -/
def tailCorners (x y : ℤ) : List TCell :=
  [(x, y + 2, 0), (x, y + 2, 5), (x + 1, y + 2, 5), (x + 1, y + 8, 5)]

/-- The lower reset path corners (`Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerCorners`). -/
def lowerCorners (x y : ℤ) (first : Bool) : List TCell :=
  let mY := y + (if first then 18 else 19)
  let mZ : ℤ := if first then 1 else 0
  ([(x, y + 8, 4), (x, y + 9, 4), (x - 1, y + 9, 4), (x - 1, y + 9, 9), (x - 1, mY, 9),
    (x - 1, mY, mZ), (x, mY, mZ)] : List TCell) ++
  (if first then
    ([(x + 1, mY, mZ), (x + 1, mY, -1), (x - 1, mY, -1), (x - 1, y + 8, -1),
      (x - 1, y + 8, 5)] : List TCell)
  else ([(x, mY, -1), (x - 1, mY, -1), (x - 1, y + 8, -1), (x - 1, y + 8, 5)] : List TCell))

/-- The head path corners (`Tile.Construction.Passes.Delay.StructuralRouteGeometry.headCorners`). -/
def headCorners (x y : ℤ) : List TCell :=
  [(x, y + 8, 6), (x - 2, y + 8, 6), (x - 2, y + 8, 11), (x - 2, y + 24, 11),
   (x - 2, y + 24, 4), (x - 2, y + 25, 4), (x, y + 25, 4), (x + 2, y + 25, 4),
   (x + 2, y + 25, -1), (x, y + 25, -1), (x, y + 18, -1), (x, y + 18, 0)]

/-- The guide from the return column's foot to the fork at `(31, 1, 0)`. -/
def guideTail : List TCell :=
  [(12, 1, 0), (12, 6, 0), (12, 6, 7), (31, 6, 7), (31, 9, 7), (31, 9, 6), (31, 7, 6),
   (26, 7, 6), (26, 7, 0), (26, 1, 0), (31, 1, 0)]

/-- The turning points of the station of parity `p` and read bit `b`. -/
def stationTurns (p b : Bool) : List TCell :=
  let x₀ := storeX p
  let ys := startY b
  let top := storeY b + 1
  let r : ℤ := if b then 2 else 0
  ([(-1, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0), (2, r, 0), (1, r, 0), (1, ys, 0),
    (x₀, ys, 0), (x₀, ys, 2), (x₀, 13, 2), (x₀, 13, -5), (x₀, top, -5)] : List TCell) ++
  (if p then
    ([(-1, top, -6), (2, top, -6), (2, top, -7), (4, top, -7), (4, top, -4), (4, 20, -4),
      (5, 20, -4), (5, 12, -4), (5, 12, 3), (5, 1, 3), (5, 1, 0)] : List TCell)
  else
    ([(2, top, -5), (2, top, -7), (3, top, -7)] : List TCell) ++
      (if b then ([(3, 19, -7)] : List TCell) else []) ++
      ([(3, 19, -4), (3, 12, -4), (3, 12, 3), (3, 1, 3), (3, 1, 0)] : List TCell)) ++
  guideTail

/-- The turning points of the unsheared station of parity `p`, read bit `b` and written bit `w`. -/
def flatStationTurns (p b w : Bool) : List TCell :=
  let x₀ := storeX p
  let ys := startY b
  let top := storeY w + 1
  let r : ℤ := if b then 2 else 0
  ([(-1, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0), (2, r, 0), (1, r, 0), (1, ys, 0),
    (x₀, ys, 0), (x₀, ys, 2), (x₀, top, 2)] : List TCell) ++
  (if p then
    ([(-1, top, 1), (2, top, 1), (2, top, 0), (4, top, 0), (4, top, 3), (4, 20, 3), (5, 20, 3),
      (5, 1, 3), (5, 1, 0)] : List TCell)
  else
    ([(2, top, 2), (2, top, 0), (3, top, 0)] : List TCell) ++
      (if w then ([(3, 19, 0)] : List TCell) else []) ++
      ([(3, 19, 3), (3, 1, 3), (3, 1, 0)] : List TCell)) ++
  guideTail

/-- The turning points of the prefix. -/
def prefixTurns : List TCell := [(31, 2, 0), (31, 2, 5), (32, 2, 5), (32, 8, 5), (31, 8, 5)]

/-- The turning points of the return segment (`east`: the first segment). -/
def segTurns (east : Bool) : List TCell :=
  let y : ℤ := if east then 18 else 19
  let za : ℤ := if east then -6 else -7
  let xb : ℤ := if east then 32 else 31
  [(31, 8, 4), (31, 9, 4), (30, 9, 4), (30, 9, 9), (30, 13, 9), (30, 13, 2), (30, y, 2),
   (30, y, za), (xb, y, za), (xb, y, -8), (30, y, -8), (30, 12, -8), (30, 12, -1),
   (30, 8, -1), (30, 8, 5), (-1, 8, 5)]

/-- The turning points of the head. -/
def headTurns : List TCell :=
  [(-1, 8, 6), (-3, 8, 6), (-3, 8, 11), (-3, 13, 11), (-3, 13, 4), (-3, 24, 4), (-3, 24, -3),
   (-3, 25, -3), (1, 25, -3), (1, 25, -8), (-1, 25, -8), (-1, 18, -8), (-1, 18, -7)]

end Rule

open Tile.Geometry.Segments (polyline)

/-- Cells of piece `stationB0`, parity `e` (every pass). -/
def cellsEStationB0 : List (ℤ × ℤ × ℤ) :=
  polyline (Rule.stationTurns false false)

/-- Cells of piece `stationB1`, parity `e` (every pass). -/
def cellsEStationB1 : List (ℤ × ℤ × ℤ) :=
  polyline (Rule.stationTurns false true)

/-- Cells of piece `prefix`, parity `e` (every pass). -/
def cellsEPrefix : List (ℤ × ℤ × ℤ) :=
  polyline Rule.prefixTurns

/-- Cells of piece `segEast`, parity `e` (every pass). -/
def cellsESegEast : List (ℤ × ℤ × ℤ) :=
  polyline (Rule.segTurns true)

/-- Cells of piece `segWest`, parity `e` (every pass). -/
def cellsESegWest : List (ℤ × ℤ × ℤ) :=
  polyline (Rule.segTurns false)

/-- Cells of piece `head`, parity `e` (every pass). -/
def cellsEHead : List (ℤ × ℤ × ℤ) :=
  polyline Rule.headTurns

/-- Cells of piece `stationB0`, parity `o` (every pass). -/
def cellsOStationB0 : List (ℤ × ℤ × ℤ) :=
  polyline (Rule.stationTurns true false)

/-- Cells of piece `stationB1`, parity `o` (every pass). -/
def cellsOStationB1 : List (ℤ × ℤ × ℤ) :=
  polyline (Rule.stationTurns true true)

/-- Cells of piece `prefix`, parity `o` (every pass). -/
def cellsOPrefix : List (ℤ × ℤ × ℤ) :=
  polyline Rule.prefixTurns

/-- Cells of piece `segEast`, parity `o` (every pass). -/
def cellsOSegEast : List (ℤ × ℤ × ℤ) :=
  polyline (Rule.segTurns true)

/-- Cells of piece `segWest`, parity `o` (every pass). -/
def cellsOSegWest : List (ℤ × ℤ × ℤ) :=
  polyline (Rule.segTurns false)

/-- Cells of piece `head`, parity `o` (every pass). -/
def cellsOHead : List (ℤ × ℤ × ℤ) :=
  polyline Rule.headTurns

end Tile.Construction.Passes.Tdn.TDNKGenerated


