-- Prove2me | Definitions.hex_d8.hex_1f.Def_Tile_Checker_TreeStock
-- name    : Tile_Checker_TreeStock
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:30:33.641329+00:00
-- url     : https://prove2.me/theorems/d81f3c5f-1851-4af4-813e-94ba309d099b
-- title:
--   Tile.Checker.TreeStock
-- statement:
--   Large physical stocks stored as index trees.
--
--   Definition layer of module `Tile.Checker.TreeStock` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/TreeStock.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_81.hex_f0.Def_Tile_Checker_FiniteSingletonTraceCertificate
import Definitions.hex_6c.hex_0a.Def_Tile_Checker_IndexTree
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

def xm : Direction 3 := ⟨0, .negative⟩

def xp : Direction 3 := ⟨0, .positive⟩

def ym : Direction 3 := ⟨1, .negative⟩

def yp : Direction 3 := ⟨1, .positive⟩

def zm : Direction 3 := ⟨2, .negative⟩

def zp : Direction 3 := ⟨2, .positive⟩

/-- A lattice point of `ℤ³`. -/
def pos (x y z : ℤ) : Position 3 := ![x, y, z]

/-- A tile type as six numeric face codes (`0` for a blank face, `c + 1` for
the label with code `c`), in the order `xm xp ym yp zm zp`. -/
structure TileRow where
  xmCode : Nat
  xpCode : Nat
  ymCode : Nat
  ypCode : Nat
  zmCode : Nat
  zpCode : Nat
  deriving DecidableEq, Repr

/-- The row with six blank faces (the default of an out-of-range lookup). -/
def blankRow : TileRow := ⟨0, 0, 0, 0, 0, 0⟩

/-- The face code of a row in a direction. -/
def TileRow.code (r : TileRow) (q : Direction 3) : Nat :=
  if q = xm then r.xmCode else if q = xp then r.xpCode else
  if q = ym then r.ymCode else if q = yp then r.ypCode else
  if q = zm then r.zmCode else r.zpCode

variable (N : ℕ)

/-- Decode a face code into a glue port over `N` labels. -/
def decodePort : Nat → GluePort (Fin N)
  | 0 => none
  | n + 1 => if h : n < N then some ⟨n, h⟩ else none

/-- The numeric code of a glue port (`0` for blank). -/
def faceCode : GluePort (Fin N) → Nat
  | none => 0
  | some label => label.val + 1

/-- Every label binds with strength one. -/
def physics : GluePhysics (Fin N) where
  strength := fun _ => 1

/-- The physical tile of a row. -/
def TileRow.toPhysical (r : TileRow) : PhysicalTile 3 (Fin N) :=
  fun q => decodePort N (r.code q)

variable {N}

/-- A stock stored as index trees: the rows, and for each direction the label
buckets (bucket `c` lists the rows with face code `c + 1`). -/
structure Stock where
  rows : T TileRow
  bucket : Direction 3 → T (List Nat)

namespace Stock

variable (s : Stock)

/-- The number of rows. -/
def count : Nat := s.rows.size

/-- The row at an index, by tree descent (`blankRow` out of range). -/
def rowAt (i : Nat) : TileRow := (s.rows.get? i).getD blankRow

/-- The physical tile at an index. -/
def tileAt (i : Nat) : PhysicalTile 3 (Fin N) := (s.rowAt i).toPhysical N

/-- **The tile set of the stock**: the physical tiles of rows `0 .. count - 1`. -/
def tileSet : Finset (PhysicalTile 3 (Fin N)) :=
  ((List.range s.count).map (s.tileAt (N := N))).toFinset

/-- The bucket of label code `c` in direction `d`. -/
def bucketAt (d : Direction 3) (c : Nat) : List Nat := ((s.bucket d).get? c).getD []

/-- **The certificate of a stock**: exact tree sizes, sound and complete
buckets. -/
structure OK : Prop where
  rows_wf : s.rows.wfB = true
  bucket_wf : ∀ d, (s.bucket d).wfB = true
  bucket_size : ∀ d, (s.bucket d).size ≤ N
  sound : ∀ d c i, i ∈ s.bucketAt d c → i < s.count ∧ (s.rowAt i).code d = c + 1
  complete : ∀ d i, i < s.count → ∀ c, (s.rowAt i).code d = c + 1 → i ∈ s.bucketAt d c

/-- The receiver fibre of a port key: blank ports by definition, labels by
their bucket. -/
def portFiber (key : PortKey 3 (Fin N)) : Finset (PhysicalTile 3 (Fin N)) :=
  match key.2 with
  | none => (s.tileSet (N := N)).filter fun t => t key.1 = none
  | some l => ((s.bucketAt key.1 l.val).map (s.tileAt (N := N))).toFinset

/-- The receiver index of the stock. -/
def portIndex : PortIndex 3 (Fin N) where
  keys := Finset.univ
  fiber := s.portFiber

variable {s}

theorem mem_tileSet_iff (tile : PhysicalTile 3 (Fin N)) :
    tile ∈ s.tileSet ↔ ∃ i, i < s.count ∧ s.tileAt i = tile := by
  simp [tileSet]

variable (s)

/-- The row indices receiving the face of row `r` in direction `out`. -/
def receiversIdx (r : TileRow) (out : Direction 3) : List Nat :=
  match r.code out with
  | 0 => []
  | c + 1 => s.bucketAt out.opposite c

variable {s}

variable (s)

/-- The direction from a cell to an adjacent one (`xp` if not adjacent). -/
def routeDirection (current next : Position 3) : Direction 3 :=
  ((directions 3).find? fun d => decide (nbr current d = next)).getD xp

/-- A route of `(position, row index)` pairs is forced from the occupied
cells: at every step the next cell is the adjacent vacant cell whose unique
receiver is the next row, and every other face of the current tile either
points at an occupied cell or has no receiver in the whole stock. -/
def rawRouteCheck : List (Position 3) → List (Position 3 × Nat) → Bool
  | _, [] => true
  | _, [_] => true
  | occupied, current :: next :: rest =>
      let out := routeDirection current.1 next.1
      let r := s.rowAt current.2
      decide (nbr current.1 out = next.1) &&
      decide (next.1 ∉ occupied) &&
      decide (s.receiversIdx r out = [next.2]) &&
      ((directions 3).all fun d => decide (d = out) ||
        decide (nbr current.1 d ∈ occupied) || decide (s.receiversIdx r d = [])) &&
      rawRouteCheck (current.1 :: occupied) (next :: rest)

/-- The physical move of a numeric route entry. -/
def decode (e : Position 3 × Nat) : PhysicalMove 3 (Fin N) := (e.1, s.tileAt e.2)

variable {s}

end Stock

end Tile.Checker.TreeStock


