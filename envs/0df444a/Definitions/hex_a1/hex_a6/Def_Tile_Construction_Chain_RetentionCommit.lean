-- Prove2me | Definitions.hex_a1.hex_a6.Def_Tile_Construction_Chain_RetentionCommit
-- name    : Tile_Construction_Chain_RetentionCommit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:59:24.233815+00:00
-- url     : https://prove2.me/theorems/a1a6cb1a-fbe5-4dbf-b478-c504bd201e44
-- title:
--   Tile.Construction.Chain.RetentionCommit
-- statement:
--   R5 transit: one sender per cell, receiving strips, and commit before transit.
--
--   Definition layer of module `Tile.Construction.Chain.RetentionCommit` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/RetentionCommit.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_e7.hex_f2.Def_Tile_Construction_Chain_RetentionHome
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- The unit direction of face `f`: `rot1^f (0, 1, 0)`. -/
def dirOf : Fin 4 → Pt
  | 0 => (0, 1, 0)
  | 1 => (1, 0, 0)
  | 2 => (0, -1, 0)
  | 3 => (-1, 0, 0)

/-- The face each site crosses, in the sender's unrotated frame (census
neighbours `(0,1,0)`, `(1,0,0)`, `(−1,0,0)`). -/
def faceIdx : Site → Fin 4
  | .c0tdn => 0
  | .c1tdn => 1
  | .c3stage4 => 3
  | .c3stage5 => 3
  | .c3tdn => 3

/-- The face a site crosses when the sender runs on side `side`. -/
def face (side : Fin 4) (s : Site) : Fin 4 := side + faceIdx s

/-- The centred cube `[−H, H)³`. -/
def InCube (H : ℤ) (w : Pt) : Prop :=
  -H ≤ w.1 ∧ w.1 < H ∧ -H ≤ w.2.1 ∧ w.2.1 < H ∧ -H ≤ w.2.2 ∧ w.2.2 < H

/-- **The receiving strip of face `f`**, in the receiving block's centred frame:
within 123 cells of the entered face (the face opposite `dirOf f`), on that face's
incoming half. -/
def InStrip (H : ℤ) : Fin 4 → Pt → Prop
  | 0, w => -H ≤ w.2.1 ∧ w.2.1 ≤ -H + 123 ∧ -H < w.1 ∧ w.1 ≤ -1 ∧ -H ≤ w.2.2 ∧ w.2.2 < H
  | 1, w => -H ≤ w.1 ∧ w.1 ≤ -H + 123 ∧ 1 ≤ w.2.1 ∧ w.2.1 < H ∧ -H ≤ w.2.2 ∧ w.2.2 < H
  | 2, w => H - 124 ≤ w.2.1 ∧ w.2.1 < H ∧ 1 ≤ w.1 ∧ w.1 < H ∧ -H ≤ w.2.2 ∧ w.2.2 < H
  | 3, w => H - 124 ≤ w.1 ∧ w.1 < H ∧ -H < w.2.1 ∧ w.2.1 ≤ -1 ∧ -H ≤ w.2.2 ∧ w.2.2 < H

/-- Coordinates relative to the neighbour block in direction `f`. -/
def recv (c : ℤ) (f : Fin 4) (w : Pt) : Pt :=
  (w.1 - c * (dirOf f).1, w.2.1 - c * (dirOf f).2.1, w.2.2 - c * (dirOf f).2.2)

theorem half_ge (n : ℕ) : 170 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  rw [halfScale_eq]; omega

/-- The cell at centred offset `w` of block `q`. -/
def at_ (n : ℕ) (q : Position 3) (w : Pt) : Position 3 :=
  fun k => scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k

theorem place_eq_at (n : ℕ) (b : Position 3) (side : ℕ) (v : Pt) :
    place n b side v = at_ n b (rot v side) := rfl

end Tile.Construction.Chain.RetentionCommit


