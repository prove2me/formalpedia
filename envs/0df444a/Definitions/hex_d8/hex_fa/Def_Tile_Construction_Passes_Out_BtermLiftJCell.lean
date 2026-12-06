-- Prove2me | Definitions.hex_d8.hex_fa.Def_Tile_Construction_Passes_Out_BtermLiftJCell
-- name    : Tile_Construction_Passes_Out_BtermLiftJCell
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:27:08.21003+00:00
-- url     : https://prove2.me/theorems/d8fa0168-af39-4379-997c-94b1437e5495
-- title:
--   Tile.Construction.Passes.Out.BtermLiftJCell
-- statement:
--   Integer cells of the keyed-return and LIFT_1 checks.
--
--   Definition layer of module `Tile.Construction.Passes.Out.BtermLiftJCell` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/BtermLiftJCell.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_26.hex_73.Def_Tile_Construction_Family_SelectKeyedRoute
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
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

/-- An integer cell. -/
abbrev Pt := ℤ × ℤ × ℤ

/-- The unit vector of a direction. -/
def dv (d : Direction 3) : Pt :=
  let c : ℤ := match d.sign with | .positive => 1 | .negative => -1
  if d.axis = 0 then (c, 0, 0) else if d.axis = 1 then (0, c, 0) else (0, 0, c)

/-- One step. -/
def mv (c : Pt) (d : Direction 3) : Pt := c + dv d

/-- The lattice position of a cell. -/
def P (c : Pt) : Position 3 := ![c.1, c.2.1, c.2.2]

/-- The six directions. -/
def dirs : List (Direction 3) := [xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ


