-- Prove2me | Definitions.hex_4d.hex_7c.Def_Tile_Construction_Chain_DataCore
-- name    : Tile_Construction_Chain_DataCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T02:16:41.516035+00:00
-- url     : https://prove2.me/theorems/4d7c2615-eeb0-42b3-8b8b-32da9895aab8
-- title:
--   Tile.Construction.Chain.Data core
-- statement:
--   Defines the lattice cells, template entries, translations, local blockers, turning points, and separation predicates for the chain from the Q6SER handoff to the PROBE6 launch.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/Data.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_44.hex_49.Def_Tile_Construction_Prefix_ReaderChain
import Lean.Elab.Tactic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

/-- A lattice cell as an integer triple. -/
abbrev Cell := ℤ × ℤ × ℤ

/-- A template entry `(x, y, z, stock row)`. -/
abbrev Entry := ℤ × ℤ × ℤ × ℕ

/-- The cell of a template entry. -/
def Entry.cell (e : Entry) : Cell := (e.1, e.2.1, e.2.2.1)

/-- The lattice position of a cell. -/
def cellPos (c : Cell) : Position 3 := pos c.1 c.2.1 c.2.2

/-- A template entry as a stock route entry. -/
def ent (e : Entry) : Position 3 × Nat := (cellPos e.cell, e.2.2.2)

/-- Translate a cell by a vector. -/
def addCell (v c : Cell) : Cell := (v.1 + c.1, v.2.1 + c.2.1, v.2.2 + c.2.2)

/-- Translate a template entry by a vector (the stock row is kept). -/
def atE (v : Cell) (e : Entry) : Entry := (v.1 + e.1, v.2.1 + e.2.1, v.2.2 + e.2.2.1, e.2.2.2)

/-- Translate a template. -/
def atL (v : Cell) (L : List Entry) : List Entry := L.map (atE v)

/-- The origin of column `c` (pitch `32` along `x`). -/
def col (c : ℤ) : Cell := (32 * c, 0, 0)

/-- The first entry of a template. -/
def headE (k : CKind) : Entry := (chainTmpl k).headD (0, 0, 0, 0)

/-- The cells of a template. -/
def cellsK (k : CKind) : List Cell := (chainTmpl k).map Entry.cell

/-- The column offset from a piece to the next one. -/
def dOf : CKind → CKind → ℤ
  | .M, .HE => 1
  | .HE, .Q => 1
  | .Q, .Q => 1
  | .W, .HS => 0
  | .HS, .X => 0
  | _, _ => -1

/-- **The local blockers of a step**, in the frame of the current piece: the
producer of the piece's first tile (an earlier piece or an external cell) and
the reader cell of its fork. -/
def blkOf : CKind → CKind → List Cell
  | .P, .F => [(-1, 1, 0), (-1, 8, 6)]
  | .F, .M => [(-1, 8, 6), (31, 8, 5)]
  | .M, .M => [(-1, 8, 6), (31, 8, 5)]
  | .M, .HE => [(-1, 8, 4), (31, 8, 5)]
  | .HE, .Q => [(-33, 8, 5), (-1, 19, -1)]
  | .Q, .Q => [(-32, 19, -1), (-1, 19, -1)]
  | .Q, .TC => [(-32, 19, -1), (0, 18, -1)]
  | .TC, .W => [(-3, 18, -16), (32, 19, -1)]
  | .W, .W => [(-3, 18, -16), (30, 18, -16)]
  | .W, .HS => [(-2, 18, -15), (30, 18, -16)]
  | .HS, .X => [(-2, 18, -16)]
  | _, _ => []

/-- The first entry of the next piece, in the frame of the current one. -/
def nxRel (k k' : CKind) : Entry := atE (col (dOf k k')) (headE k')

/-- The turning points of a template, in the frame of its column. -/
def chainTurns : CKind → List Cell
  | .P => [(-1, 2, 0), (-1, 2, 5), (0, 2, 5), (0, 8, 5), (-1, 8, 5)]
  | .F => [(31, 8, 4), (31, 9, 4), (30, 9, 4), (30, 9, 9), (30, 18, 9), (30, 18, 1), (32, 18, 1),
      (32, 18, -1), (30, 18, -1), (30, 8, -1), (30, 8, 5), (-1, 8, 5)]
  | .M => [(31, 8, 4), (31, 9, 4), (30, 9, 4), (30, 9, 9), (30, 19, 9), (30, 19, 0), (31, 19, 0),
      (31, 19, -1), (30, 19, -1), (30, 8, -1), (30, 8, 5), (-1, 8, 5)]
  | .HE => [(-33, 8, 6), (-35, 8, 6), (-35, 8, 11), (-35, 24, 11), (-35, 24, 4), (-35, 25, 4),
      (-31, 25, 4), (-31, 25, -1), (-33, 25, -1), (-33, 18, -1), (-33, 18, -2), (-1, 18, -2),
      (-1, 19, -2), (0, 19, -2), (0, 19, -1)]
  | .Q => [(-32, 18, -1), (-32, 18, -2), (-1, 18, -2), (-1, 19, -2), (0, 19, -2), (0, 19, -1)]
  | .TC => [(31, 19, -1), (31, 20, -1), (31, 20, -2), (33, 20, -2), (33, 2, -2), (33, 2, -14),
      (31, 2, -14), (31, 2, -17), (32, 2, -17), (32, 17, -17), (32, 17, -13), (32, 18, -13),
      (31, 18, -13), (31, 16, -13), (31, 16, -17), (-2, 16, -17), (-2, 18, -17), (-2, 18, -16)]
  | .W => [(30, 18, -15), (30, 19, -15), (30, 19, -14), (31, 19, -14), (31, 19, -16), (29, 19, -16),
      (29, 19, -17), (-2, 19, -17), (-2, 18, -17), (-2, 18, -16)]
  | .HS => [(-3, 18, -16), (-3, 17, -16), (-1, 17, -16), (-1, 17, -14), (-1, 18, -14)]
  | .X => [(-1, 18, -13)]

/-- **Kernel separation check.**  No cell of `L1` at column `a` meets a cell of
`L2` at column `b` whenever `bad (b - a)` holds. -/
def sepX (bad : ℤ → Bool) (L1 L2 : List Cell) : Bool :=
  L1.all fun p => L2.all fun q =>
    !(decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) &&
      decide ((p.1 - q.1) % 32 = 0) && bad ((p.1 - q.1) / 32))

/-- The column offsets `b - a` at which a template of kind `k` at column `a`
meets a template of kind `k'` at column `b` (besides `0` for `k = k'`). -/
def clashB : CKind → CKind → ℤ → Bool
  | .P, .F, d => decide (d = 0)
  | .P, .M, d => decide (d = 0)
  | .F, .P, d => decide (d = 0)
  | .F, .M, d => decide (d = 0)
  | .F, .HE, d => decide (d = 2)
  | .F, .Q, d => decide (d = 2)
  | .M, .P, d => decide (d = 0)
  | .M, .F, d => decide (d = 0)
  | .M, .HE, d => decide (d = 2)
  | .M, .TC, d => decide (d = 0)
  | .HE, .F, d => decide (d = -2)
  | .HE, .M, d => decide (d = -2)
  | .HE, .HE, d => decide (d = -1 ∨ d = 1)
  | .HE, .Q, d => decide (d = -1 ∨ d = 0)
  | .HE, .TC, d => decide (d = -2)
  | .Q, .F, d => decide (d = -2)
  | .Q, .HE, d => decide (d = 0 ∨ d = 1)
  | .Q, .TC, d => decide (d = -2)
  | .TC, .M, d => decide (d = 0)
  | .TC, .HE, d => decide (d = 2)
  | .TC, .Q, d => decide (d = 2)
  | .TC, .TC, d => decide (d = -1 ∨ d = 1)
  | .TC, .W, d => decide (d = 0)
  | .TC, .X, d => decide (d = 1)
  | .W, .TC, d => decide (d = 0)
  | .X, .TC, d => decide (d = -1)
  | _, _, _ => false

/-- The offsets that must be separated for a pair of kinds. -/
def badT (k k' : CKind) (d : ℤ) : Bool :=
  !(clashB k k' d) && !(decide (k = k') && decide (d = 0))

/-- The column offsets at which two cells with `x ∈ [-35, 33]` can share a lattice column. -/
def nearD : List ℤ := [-2, -1, 0, 1, 2]

/-- The external blocker kinds: the fork of the last Q6SER station, the guide
and the DRP cells of the working row, the seal marks and the seal west cell. -/
inductive BKind where
  | qfork | guide | drp | mark | bw
  deriving DecidableEq, Repr

/-- The cell of an external blocker, in the frame of its column. -/
def bCell : BKind → Cell
  | .qfork => (-1, 1, 0)
  | .guide => (-1, 8, 6)
  | .drp => (-1, 8, 4)
  | .mark => (-3, 18, -16)
  | .bw => (-2, 18, -15)

/-- The column offsets at which a blocker meets a template. -/
def bclashB : BKind → CKind → ℤ → Bool
  | .guide, .HE, d => decide (d = 1)
  | .drp, .F, d => decide (d = -1)
  | .drp, .M, d => decide (d = -1)
  | .mark, .HS, d => decide (d = 0)
  | .bw, .W, d => decide (d = -1)
  | _, _, _ => false

end Tile.Construction.Chain.Chain


