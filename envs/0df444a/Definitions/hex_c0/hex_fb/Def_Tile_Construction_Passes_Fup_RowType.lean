-- Prove2me | Definitions.hex_c0.hex_fb.Def_Tile_Construction_Passes_Fup_RowType
-- name    : Tile_Construction_Passes_Fup_RowType
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:09:48.907815+00:00
-- url     : https://prove2.me/theorems/c0fbbfc3-3a8c-41f7-a1ba-56da1004e565
-- title:
--   Tile.Construction.Passes.Fup.RowType
-- statement:
--   FUP stock rows: the row type.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.RowType` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/RowType.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_af.hex_6c.Def_Tile_ATAM_TileType
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry

abbrev Label := Fin 7888

abbrev PhysicalTile := TileType 3 (GluePort Label)

def xm : Direction 3 := ⟨0, .negative⟩

def xp : Direction 3 := ⟨0, .positive⟩

def ym : Direction 3 := ⟨1, .negative⟩

def yp : Direction 3 := ⟨1, .positive⟩

def zm : Direction 3 := ⟨2, .negative⟩

def zp : Direction 3 := ⟨2, .positive⟩

def mk (a b c d e f : GluePort Label) : PhysicalTile := fun q =>
  if q = xm then a else if q = xp then b else
  if q = ym then c else if q = yp then d else
  if q = zm then e else f

/-- Six face codes of a stock row (`0` blank, `c + 1` label `c`). -/
structure TileRow where
  xmCode : Nat
  xpCode : Nat
  ymCode : Nat
  ypCode : Nat
  zmCode : Nat
  zpCode : Nat
  deriving DecidableEq, Repr

def decodePort : Nat → GluePort Label
  | 0 => none
  | Nat.succ n => if h : n < 7888 then some ⟨n, h⟩ else none

def TileRow.toPhysical (r : TileRow) : PhysicalTile :=
  Tile.Construction.Passes.Fup.PieceGenerated.mk (decodePort r.xmCode) (decodePort r.xpCode)
    (decodePort r.ymCode) (decodePort r.ypCode)
    (decodePort r.zmCode) (decodePort r.zpCode)

end Tile.Construction.Passes.Fup.PieceGenerated


