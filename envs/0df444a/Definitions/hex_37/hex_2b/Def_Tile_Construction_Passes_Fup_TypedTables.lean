-- Prove2me | Definitions.hex_37.hex_2b.Def_Tile_Construction_Passes_Fup_TypedTables
-- name    : Tile_Construction_Passes_Fup_TypedTables
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:42:52.137992+00:00
-- url     : https://prove2.me/theorems/372b128d-3a78-4c44-b365-24b3220d2ff8
-- title:
--   Tile.Construction.Passes.Fup.TypedTables
-- statement:
--   The pass-`0` FUP route tables from the generator.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.TypedTables` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/TypedTables.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_7c.hex_14.Def_Tile_Construction_Passes_Fup_TypedFamily

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedTables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 templatesP stationTiles routeTiles tileBitDep faces)

/-- **The row of a typed tile**: its first occurrence in the serial pass. -/
def rowOf (t : PhysicalTile 3 FLab) : ℕ := templates0.findIdx fun r => decide (r = faces t)

/-- An entry of a typed move: its cell shifted by `dx` in `x`, and its row. -/
def entOf {α : Type} (dx : ℤ) (g : α → FLab) (m : Position 3 × PhysicalTile 3 α) : ℤ × ℤ × ℤ × ℕ :=
  (m.1 0 + dx, m.1 1, m.1 2, rowOf (relabel g m.2))

/-- Station `b` of parity `p`. -/
def stationT (p : Parity) (b : Bool) : List (ℤ × ℤ × ℤ × ℕ) :=
    (stationL p b b).map (entOf 0 (stL p b))

/-- The route's tail (`first`), in its station's frame. -/
def firstT (p : Parity) : List (ℤ × ℤ × ℤ × ℕ) := TR.map (entOf (-31) (rtL p))

/-- A segment: the lower path (`east`: the eastmost one) and the west chain. -/
def segT (p : Parity) (east : Bool) : List (ℤ × ℤ × ℤ × ℕ) :=
  (LoR east ++ WR).map (entOf (-31) (rtL p))

/-- The route's head, in the westmost station's frame. -/
def headT (p : Parity) : List (ℤ × ℤ × ℤ × ℕ) := HR.map (entOf 1 (rtL p))

/-- Station `1` is station `0` except for its bit-dependent tiles: each of its tiles is
bit-dependent or has the faces of a tile of station `0` (one check per parity over the two
parameter-free stations). -/
def station1B (p : Parity) : Bool :=
  (stationTiles p true).all fun t =>
    tileBitDep t || (stationTiles p false).any fun u => decide (faces u = faces t)

end Tile.Construction.Passes.Fup.TypedTables


