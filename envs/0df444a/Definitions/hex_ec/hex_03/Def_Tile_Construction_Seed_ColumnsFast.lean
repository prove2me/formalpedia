-- Prove2me | Definitions.hex_ec.hex_03.Def_Tile_Construction_Seed_ColumnsFast
-- name    : Tile_Construction_Seed_ColumnsFast
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:35:15.697684+00:00
-- url     : https://prove2.me/theorems/ec035e98-c508-442a-ad74-9d874644a149
-- title:
--   Tile.Construction.Seed.ColumnsFast
-- statement:
--   Linear-pass forms of the column-template checks.
--
--   Definition layer of module `Tile.Construction.Seed.ColumnsFast` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/ColumnsFast.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f5.hex_a2.Def_Tile_Construction_Seed_Columns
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

/-- The window of coordinates in which keys are injective. -/
def inWin (x y z : ℤ) : Bool :=
  decide (-80 ≤ x) && decide (x < 80) && decide (-40 ≤ y) && decide (y < 32) &&
    decide (-2 ≤ z) && decide (z < 22)

/-- A numeric key of a coordinate triple. -/
def wKey (x y z : ℤ) : ℕ :=
  (x + 80).toNat + 160 * ((y + 40).toNat + 72 * (z + 2).toNat)

/-- The key of an entry. -/
def entryKey (e : Entry) : ℕ := wKey e.x e.y e.z

/-- Bit mask of the keys of the entries. -/
def entryMask (l : List Entry) : ℕ := l.foldl (fun m e => m ||| 2 ^ entryKey e) 0

/-- Every key of the list is new when inserted into the growing mask. -/
def distinctBits : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: ks, m => !(m.testBit k) && distinctBits ks (m ||| 2 ^ k)

/-- Linear check of `nodupB`. -/
def nodupFast (l : List Entry) : Bool := distinctBits (l.map entryKey) 0

/-- A bridge witness: entry indices and a direction. -/
def bridgeAt (tm : List Entry) (w : ℕ × ℕ × ℕ) : Bool :=
  match tm[w.1]?, tm[w.2.1]? with
  | some eB, some eA => eB.route && !eA.route && decide (w.2.2 < 6) && linkB eB eA w.2.2 0
  | _, _ => false

/-- Every entry of the template lies in the window. -/
def templateInWin (tm : List Entry) : Bool := tm.all fun e => inWin e.x e.y e.z

/-- Membership of coordinates in a template, by mask. -/
def occAt (tm : List Entry) (x y z : ℤ) : Bool :=
  inWin x y z && (entryMask tm).testBit (wKey x y z)

/-- Fast form of `occB`. -/
def occFast (T : Templates) (f l : Bool) (tm : List Entry) (x y z : ℤ) : Bool :=
  occAt tm x y z ||
    (!f && allBool fun b => allBool fun f' => occAt (T b f' false) (x + 32) y z) ||
    (!l && allBool fun b => allBool fun l' => occAt (T b false l') (x - 32) y z)

/-- Every template of the family lies in the window. -/
def allInWin (T : Templates) : Bool :=
  allBool fun b => allBool fun f => allBool fun l => templateInWin (T b f l)

/-- Fast form of `facesB`. -/
def facesFast (T : Templates) (b f l : Bool) : Bool :=
  (T b f l).all fun e => (List.range 6).all fun k =>
    e.code k == 0 || portFaceB f e k ||
      occFast T f l (T b f l) (e.x + dx k) (e.y + dy k) (e.z + dz k)

/-- Fast form of the exposed-face obligations. -/
def exposedFast (T : Templates) (code : ℕ) : Bool :=
  allInWin T && (allBool fun b => allBool fun f => allBool fun l => facesFast T b f l) &&
    portB T code

/-- Bridge witnesses per template. -/
abbrev BridgeWit := Bool → Bool → Bool → ℕ × ℕ × ℕ

/-- Fast form of `templateB` with the `nodupB` and `bridgeB` parts replaced. -/
def templateFast (T : Templates) (W : BridgeWit) (b f l : Bool) : Bool :=
  nodupFast (T b f l) && walkB T f [] (T b f l) &&
    (T b f l).all (fun e => decide (e.x ≤ 32)) &&
    (f || (T b f l).all (fun e => decide (-1 ≤ e.x))) &&
    (!l || bridgeAt (T b f l) (W b f l)) && !(T b f l).isEmpty

/-- Fast form of `checksB`. -/
def checksFast (T : Templates) (W : BridgeWit) : Bool :=
  (allBool fun b => allBool fun f => allBool fun l => templateFast T W b f l) &&
    (allBool fun b => allBool fun f => allBool fun b' => allBool fun l' =>
      adjB (T b f false) (T b' false l'))

end Tile.Construction.Seed.Columns


