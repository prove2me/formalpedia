-- Prove2me | Definitions.hex_5f.hex_19.Def_Tile_Construction_Encoding_TileSetEncoder
-- name    : Tile_Construction_Encoding_TileSetEncoder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:25:38.945811+00:00
-- url     : https://prove2.me/theorems/5f1922fb-8a51-4591-ba8b-a936102f458e
-- title:
--   Tile.Construction.Encoding.TileSetEncoder
-- statement:
--   The Figure-13 encoding of a whole target tile set, and the output layer's read.
--
--   Definition layer of module `Tile.Construction.Encoding.TileSetEncoder` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Encoding/TileSetEncoder.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_02.hex_83.Def_Tile_Construction_Encoding_SideEncoder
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Encoding.TileSetEncoder

open ATAM Geometry Simulation Tile.Construction.Encoding.SideEncoder

/-- The four compass sides printed, in Figure 13's order, for one tile type. -/
inductive Side4
  | N
  | E
  | S
  | W
  deriving DecidableEq, Repr

namespace Side4

/-- The planar face named by a compass side.  Axis `1` is north/south, axis `0`
is east/west; the positive sign points north and east. -/
def dir : Side4 → Direction 2
  | N => ⟨1, .positive⟩
  | E => ⟨0, .positive⟩
  | S => ⟨1, .negative⟩
  | W => ⟨0, .negative⟩

/-- The opposite compass side. -/
def opp : Side4 → Side4
  | N => S
  | E => W
  | S => N
  | W => E

/-- `opp` is the compass reading of `Direction.opposite`. -/
@[simp]
theorem dir_opp (s : Side4) : s.opp.dir = s.dir.opposite := by
  cases s <;> rfl

end Side4

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- The Figure-13 string of one compass side of one target tile. -/
def sideString4 (t' : TargetTile code) (s : Side4) :
    List (Mark × Fin code.tiles.length) :=
  Tile.Construction.Encoding.SideEncoder.sideString code hcode t' s.dir

/-- One entry of the Figure-13 listing: a tile type's number together with the
four marked side strings printed after it. -/
structure TileRecord (code : CanonicalTargetCode 2) where
  /-- The tile type's position in the enumeration `t₀, …, t_{|T|-1}`. -/
  id : Fin code.tiles.length
  /-- The Figure-13 marked list printed for each compass side. -/
  sides : Side4 → List (Mark × Fin code.tiles.length)

/-- The record Figure 13 prints for the tile type at index `j`. -/
def record (j : Fin code.tiles.length) : TileRecord code where
  id := j
  sides s := sideString4 code hcode (tileAt code j) s

/-- **The Figure-13 listing of the whole target tile set**, in enumeration
order. -/
def encT : List (TileRecord code) :=
  List.ofFn (record code hcode)

/-- The listing has one record per target tile type. -/
theorem encT_length : (encT code hcode).length = code.tiles.length := by
  simp [encT]

/-- The `j`-th record of the listing is the record of index `j`. -/
theorem encT_getElem (j : Fin code.tiles.length) :
    (encT code hcode)[(j : ℕ)]'(by rw [encT_length]; exact j.isLt)
      = record code hcode j := by
  simp [encT]

/-- The side string the output layer reads out of the listing for tile index
`j` and compass side `s`. -/
def sideOf (j : Fin code.tiles.length) (s : Side4) :
    List (Mark × Fin code.tiles.length) :=
  ((encT code hcode)[(j : ℕ)]'(by rw [encT_length]; exact j.isLt)).sides s

/-- The record's side field is the `Tile.Construction.Encoding.SideEncoder` string of that side. -/
theorem record_sides (j : Fin code.tiles.length) (s : Side4) :
    (record code hcode j).sides s
      = Tile.Construction.Encoding.SideEncoder.sideString code hcode (tileAt code j) s.dir :=
  rfl

/-- **Extraction is the encoder.**  What the output layer pulls out of the
listing for `(j, s)` is exactly the Figure-13 string of side `dir s` of the
`j`-th target tile. -/
theorem sideOf_eq_sideString (j : Fin code.tiles.length) (s : Side4) :
    sideOf code hcode j s
      = Tile.Construction.Encoding.SideEncoder.sideString code hcode (tileAt code j) s.dir := by
  rw [sideOf, encT_getElem, record_sides]

end Tile.Construction.Encoding.TileSetEncoder


