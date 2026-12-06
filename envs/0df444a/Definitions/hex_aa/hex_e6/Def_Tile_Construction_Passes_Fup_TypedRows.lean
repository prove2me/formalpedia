-- Prove2me | Definitions.hex_aa.hex_e6.Def_Tile_Construction_Passes_Fup_TypedRows
-- name    : Tile_Construction_Passes_Fup_TypedRows
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:21:47.115957+00:00
-- url     : https://prove2.me/theorems/aae6c1cb-986f-45b6-bc6f-bba3eb3b0a10
-- title:
--   Tile.Construction.Passes.Fup.TypedRows
-- statement:
--   Row numerals of the typed pass-`0` tables, by offset.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.TypedRows` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/TypedRows.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_36.hex_c7.Def_Tile_Construction_Passes_Fup_G4Anchor
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces passLab)

open Tile.Construction.Passes.Fup.G4Rows (portCode luLab)

open Tile.Construction.Passes.Fup.G4Codec (isLaunch)

open Tile.Construction.Passes.Fup.G4Length (stationBitDep_length_even stationBitDep_length_odd templates0_length)

open Tile.Construction.Passes.Fup.G4Anchor (keyT rk afdC)

/-- The anchor key read off a face list (`keyT t = keyF (faces t)`). -/
def keyF (r : List (Option FLab)) : ℕ :=
  7889 * rk (afdC fun i => portCode ((r.getD i none).map (passLab 0))) +
    (fun i => portCode ((r.getD i none).map (passLab 0)))
      (afdC fun i => portCode ((r.getD i none).map (passLab 0)))

/-- The entry of move `o` (if any) is at cell `(x,y,z)`, and its tile has the faces of `u`. -/
def entCk {α : Type} (g : α → FLab) (dx x y z : ℤ) :
    Option (Position 3 × PhysicalTile 3 α) → Option (PhysicalTile 3 FLab) → Bool
  | some m, some u => decide (m.1 0 + dx = x ∧ m.1 1 = y ∧ m.1 2 = z) &&
                          decide (faces (relabel g m.2) = faces u)
  | _, _ => false

/-- Row of the launch tile (head of station `0`). -/
def launchIdx : Parity → ℕ
  | .even => 0
  | .odd => 433

/-- Row of the head of the route's tail. -/
def resetIdx : Parity → ℕ
  | .even => 208
  | .odd => 651

/-- Row of the head's last tile. -/
def lastIdx (p : Parity) : ℕ := resetIdx p + 224

/-- Face `i` of a tile, if it is the label `x`-test. -/
def faceB (i : ℕ) (f : FLab → Bool) : Option (PhysicalTile 3 FLab) → Bool
  | some u => match (faces u).getD i none with
    | some x => f x
    | none => false
  | none => false

/-- The LU input of either parity. -/
def isLUd (x : FLab) : Bool := decide (x = luLab .even) || decide (x = luLab .odd)

/-- A reader `lo` label (the LU input is one). -/
def isLoLab : FLab → Bool
  | .inl (.rdr _ _ (.lo _ _)) => true
  | _ => false

/-- No move of a body route piece carries the launch label on `zp`. -/
def noLaunchB (l : List MoveR) : Bool := l.all fun m => decide (m.2 zp ≠ some LR.launch)

/-- Of a station's moves only the launch at `(-1,1,1)` has an LU input on `zm`. -/
def luPosB (p : Parity) (b : Bool) : Bool :=
  (stationL p b b).all fun m => match m.2 zm with
    | some l => !isLUd (stL p b l) || decide (m.1 0 = -1 ∧ m.1 1 = 1 ∧ m.1 2 = 1)
    | none => true

end Tile.Construction.Passes.Fup.TypedRows


