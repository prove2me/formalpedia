-- Prove2me | Definitions.hex_c7.hex_51.Def_Tile_Construction_Native_RotationEquivariance
-- name    : Tile_Construction_Native_RotationEquivariance
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:27:26.146451+00:00
-- url     : https://prove2.me/theorems/c751ec8d-56b0-4d12-86d4-1f10e18eecc2
-- title:
--   Tile.Construction.Native.RotationEquivariance
-- statement:
--   Round 3, stable core item 6: rotation equivariance of the direction stock.
--
--   Definition layer of module `Tile.Construction.Native.RotationEquivariance` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/RotationEquivariance.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_59.hex_5d.Def_Tile_Geometry_QuarterTurn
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Native

open Geometry

namespace QT

/-- Composition of quarter turns: `comp a b` is "first `b`, then `a`". -/
def comp : QuarterTurn → QuarterTurn → QuarterTurn
  | .zero, b => b
  | a, .zero => a
  | .one, .one => .two
  | .one, .two => .three
  | .one, .three => .zero
  | .two, .one => .three
  | .two, .two => .zero
  | .two, .three => .one
  | .three, .one => .zero
  | .three, .two => .one
  | .three, .three => .two

/-- The design's quarter turn `ρ` (ROUND3 §2.1): `+x ↦ -y`, `+y ↦ +x`. -/
def rho : QuarterTurn := .three

/-- `ρ^j`, the turn carrying the native family `F₀` to `F_j`. -/
def rhoPow : ℕ → QuarterTurn
  | 0 => .zero
  | j + 1 => comp rho (rhoPow j)

/-- Composition acts on positions as composition of maps. -/
theorem rotatePosition_comp (a b : QuarterTurn) (p : Position 3) :
    (comp a b).rotatePosition p = a.rotatePosition (b.rotatePosition p) := by
  cases a <;> cases b <;> ext i <;> fin_cases i <;>
    simp [comp, QuarterTurn.rotatePosition]

end QT

open QT

section Composition

variable {PortState : Type*}

end Composition

variable {Label : Type*} [DecidableEq Label]

namespace RotatedCertificates

variable [DecidableEq (Position 3)]

end RotatedCertificates

end Tile.Construction.Native


