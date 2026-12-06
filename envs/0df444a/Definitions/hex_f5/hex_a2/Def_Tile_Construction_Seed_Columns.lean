-- Prove2me | Definitions.hex_f5.hex_a2.Def_Tile_Construction_Seed_Columns
-- name    : Tile_Construction_Seed_Columns
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:29:03.866215+00:00
-- url     : https://prove2.me/theorems/f5a20e2a-d41c-4419-8cd1-bd455e3f4400
-- title:
--   Tile.Construction.Seed.Columns
-- statement:
--   Column-periodic seeds: stability for every word from finitely many checks.
--
--   Definition layer of module `Tile.Construction.Seed.Columns` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/Columns.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_37.hex_73.Def_Tile_Checker_FiniteSeedCertificate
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Seed.Columns

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

/-- Glue labels are natural numbers (the generated `labelName` lists the
Python glue string of each). -/
abbrev Label := ℕ

/-- A physical tile over the natural-number labels. -/
abbrev PTile := TileType 3 (GluePort Label)

/-- Every glue has strength one (temperature-one R1/DRP/SEED stock). -/
def physics : GluePhysics Label where
  strength := fun _ => 1

/-- Face code `0` is the blank face, `n + 1` carries label `n`. -/
def decodePort : ℕ → GluePort Label
  | 0 => none
  | n + 1 => some n

/-- A lattice point. -/
def pos (x y z : ℤ) : Position 3 := ![x, y, z]

/-- The six directions in the order `xm, xp, ym, yp, zm, zp`. -/
def dirOf : ℕ → Direction 3
  | 0 => ⟨0, .negative⟩
  | 1 => ⟨0, .positive⟩
  | 2 => ⟨1, .negative⟩
  | 3 => ⟨1, .positive⟩
  | 4 => ⟨2, .negative⟩
  | _ => ⟨2, .positive⟩

/-- The index of a direction in the order of `dirOf`. -/
def dirIndex (q : Direction 3) : ℕ :=
  2 * q.axis.val + match q.sign with
    | .negative => 0
    | .positive => 1

/-- The index of the opposite direction. -/
def opp : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | _ => 4

/-- Unit displacement of direction `k`, by coordinate. -/
def dx : ℕ → ℤ
  | 0 => -1
  | 1 => 1
  | _ => 0

/-- Unit displacement of direction `k`, `y` coordinate. -/
def dy : ℕ → ℤ
  | 2 => -1
  | 3 => 1
  | _ => 0

/-- Unit displacement of direction `k`, `z` coordinate. -/
def dz : ℕ → ℤ
  | 4 => -1
  | 5 => 1
  | _ => 0

/-- One cell of a column template: its column coordinates, its six face codes
(`xm, xp, ym, yp, zm, zp`), its class (`route = true` for class `B`), and its
parent certificate (direction index `pd`, `6` for a class anchor; `prev` when
the parent lies in the previous column). -/
structure Entry where
  x : ℤ
  y : ℤ
  z : ℤ
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  route : Bool
  pd : ℕ
  prev : Bool
  deriving DecidableEq, Repr

/-- The face code of an entry in direction index `k`. -/
def Entry.code (e : Entry) : ℕ → ℕ
  | 0 => e.c0
  | 1 => e.c1
  | 2 => e.c2
  | 3 => e.c3
  | 4 => e.c4
  | _ => e.c5

/-- The physical tile of an entry. -/
def Entry.tile (e : Entry) : PTile := fun q => decodePort (e.code (dirIndex q))

/-- The absolute position of a template entry of column `i`: the column
origin is `o + (32 i, 0, 0)`. -/
def cellPos (o : Position 3) (i : ℕ) (e : Entry) : Position 3 :=
  o + pos (32 * (i : ℤ) + e.x) e.y e.z

/-- A family of column templates, indexed by bit, first, last. -/
abbrev Templates := Bool → Bool → Bool → List Entry

/-- The template of column `i` of the word `w`. -/
def colTemplate (T : Templates) (w : List Bool) (i : ℕ) : List Entry :=
  T (w.getD i false) (i == 0) (i + 1 == w.length)

/-- A template entry of column `i` as a manifest cell. -/
def colCell (o : Position 3) (i : ℕ) (e : Entry) : SeedCell 3 Label :=
  ⟨cellPos o i e, e.tile⟩

/-- The cells of column `i`. -/
def column (T : Templates) (o : Position 3) (w : List Bool) (i : ℕ) :
    Manifest 3 Label :=
  (colTemplate T w i).map (colCell o i)

/-- **The seed manifest of a word**: its columns side by side. -/
def seedManifest (T : Templates) (o : Position 3) (w : List Bool) : Manifest 3 Label :=
  (List.range w.length).flatMap (column T o w)

/-- Two entries share their column coordinates. -/
def sameCoord (e e' : Entry) : Bool := e.x == e'.x && e.y == e'.y && e.z == e'.z

/-- Distinct column coordinates within a template. -/
def nodupB : List Entry → Bool
  | [] => true
  | e :: rest => rest.all (fun e' => !sameCoord e e') && nodupB rest

/-- `e'` is the neighbour of `e` across direction `k` when `e'`'s column is
`s / 32` pitches west, and the abutting codes are one nonblank glue. -/
def linkB (e e' : Entry) (k : ℕ) (s : ℤ) : Bool :=
  decide (k < 6) && e'.x == e.x + dx k + s && e'.y == e.y + dy k && e'.z == e.z + dz k &&
    e.code k != 0 && e.code k == e'.code (opp k)

/-- The height of the class-`A` anchor (the root) of a template family: the `z` of the
first class-`A` anchor entry of the template `(false, true, false)`, else `0`.  It is `0`
for the DRP seed (root `(-1, 1, 0)`) and `7` for the TDN_12 seed (root `(-1, 1, 7)`, the
pass read at `z = 7`, gate at `z = 0`). -/
def rootZ (T : Templates) : ℤ :=
  match (T false true false).find? (fun e => !e.route && e.pd == 6) with
  | some e => e.z
  | none => 0

/-- The class anchors in column `0` coordinates: the root `(-1, 1, rootZ T)` for
class `A`, the gate `(-1, 18, 0)` for class `B`. -/
def anchorB (T : Templates) (e : Entry) : Bool :=
  if e.route then e.x == -1 && e.y == 18 && e.z == 0 else e.x == -1 && e.y == 1 && e.z == rootZ T

/-- A parent in every possible previous column (any bit, first or not, never
last). -/
def prevOK (T : Templates) (e : Entry) : Bool :=
  [false, true].all fun b => [false, true].all fun f =>
    (T b f false).any fun e' => e'.route == e.route && linkB e e' e.pd 32

/-- The parent certificate of one entry, given the entries before it. -/
def parentB (T : Templates) (first : Bool) (pre : List Entry) (e : Entry) : Bool :=
  if e.pd < 6 then
    if e.prev then !first && prevOK T e
    else pre.any fun e' => e'.route == e.route && linkB e e' e.pd 0
  else first && anchorB T e

/-- The certificate walk over a template in its listed order. -/
def walkB (T : Templates) (first : Bool) : List Entry → List Entry → Bool
  | _, [] => true
  | pre, e :: rest => parentB T first pre e && walkB T first (e :: pre) rest

/-- A class-`B` cell bonded to a class-`A` cell of the same template. -/
def bridgeB (tm : List Entry) : Bool :=
  tm.any fun eB => eB.route && tm.any fun eA =>
    !eA.route && (List.range 6).any fun k => linkB eB eA k 0

/-- A non-last template (west) and a non-first template (east, one pitch on)
share no cell. -/
def adjB (tm tm' : List Entry) : Bool :=
  (tm.filter fun e => decide (31 ≤ e.x)).all fun e =>
    (tm'.filter fun e' => decide (e'.x ≤ 0)).all fun e' =>
      !(e.x == e'.x + 32 && e.y == e'.y && e.z == e'.z)

/-- A Boolean statement for both values of a Boolean. -/
def allBool (p : Bool → Bool) : Bool := [false, true].all p

/-- The per-template obligations. -/
def templateB (T : Templates) (b f l : Bool) : Bool :=
  nodupB (T b f l) && walkB T f [] (T b f l) &&
    (T b f l).all (fun e => decide (e.x ≤ 32)) &&
    (f || (T b f l).all (fun e => decide (-1 ≤ e.x))) &&
    (!l || bridgeB (T b f l)) && !(T b f l).isEmpty

/-- **All finite obligations of a template family.** -/
def checksB (T : Templates) : Bool :=
  (allBool fun b => allBool fun f => allBool fun l => templateB T b f l) &&
    (allBool fun b => allBool fun f => allBool fun b' => allBool fun l' =>
      adjB (T b f false) (T b' false l'))

section Checks

variable {T : Templates} (hT : checksB T = true)

include hT

end Checks

section Separation

variable {T : Templates} (hT : checksB T = true) (o : Position 3)

include hT

end Separation

section Reach

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

/-- The support-restricted positive-bond relation of the seed. -/
def edge (T : Templates) (o : Position 3) (w : List Bool) : Position 3 → Position 3 → Prop :=
  RestrictedEdge (Bonded physics.interactionLaw (seedManifest T o w).raw)
    (seedManifest T o w).raw.support

/-- The anchor of a class, in absolute coordinates. -/
def anchor (T : Templates) (o : Position 3) (route : Bool) : Position 3 :=
  if route then cellPos o 0 ⟨-1, 18, 0, 0, 0, 0, 0, 0, 0, true, 6, false⟩
  else cellPos o 0 ⟨-1, 1, rootZ T, 0, 0, 0, 0, 0, 0, false, 6, false⟩

include hT

end Reach

/-- An entry sits at column coordinates `(x, y, z)`. -/
def atB (e : Entry) (x y z : ℤ) : Bool := e.x == x && e.y == y && e.z == z

/-- Column coordinates `(x, y, z)` of a column of variant `(f, l)` are
occupied: by the column itself, by every possible previous column, or by every
possible next column. -/
def occB (T : Templates) (f l : Bool) (tm : List Entry) (x y z : ℤ) : Bool :=
  tm.any (fun e' => atB e' x y z) ||
    (!f && allBool fun b => allBool fun f' => (T b f' false).any fun e' => atB e' (x + 32) y z) ||
    (!l && allBool fun b => allBool fun l' => (T b false l').any fun e' => atB e' (x - 32) y z)

/-- The port face: the `zp` face of the gate of the first column. -/
def portFaceB (f : Bool) (e : Entry) (k : ℕ) : Bool :=
  f && e.route && atB e (-1) 18 0 && k == 5

/-- Every nonblank face of every entry of a template is the port face or
points into an occupied cell. -/
def facesB (T : Templates) (b f l : Bool) : Bool :=
  (T b f l).all fun e => (List.range 6).all fun k =>
    e.code k == 0 || portFaceB f e k ||
      occB T f l (T b f l) (e.x + dx k) (e.y + dy k) (e.z + dz k)

/-- The gate carries label `code` on `zp` in every first template, and no
first template has a cell at the port `(-1, 18, 1)`. -/
def portB (T : Templates) (code : ℕ) : Bool :=
  allBool fun b => allBool fun l =>
    (T b true l).any (fun e => e.route && atB e (-1) 18 0 && e.c5 == code + 1) &&
      (T b true l).all (fun e => !atB e (-1) 18 1)

/-- **The exposed-face obligations of a template family.** -/
def exposedB (T : Templates) (code : ℕ) : Bool :=
  (allBool fun b => allBool fun f => allBool fun l => facesB T b f l) && portB T code

/-- The gate cell, `(-1, 18, 0)` in column `0`. -/
def gateCell (o : Position 3) : Position 3 := o + pos (-1) 18 0

section Exposed

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

include hT

variable {code : ℕ} (hE : exposedB T code = true)

include hE

end Exposed

/-- The eight variants. -/
def allVars : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- The seed's own tile set: every tile of every template (a finite set that
does not depend on the word). -/
def tileSet (T : Templates) : Finset PTile :=
  ((allVars.flatMap fun v => T v.1 v.2.1 v.2.2).map Entry.tile).toFinset

end Tile.Construction.Seed.Columns


