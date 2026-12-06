-- Prove2me | Definitions.hex_69.hex_ad.Def_Tile_Construction_Chain_DelayBox
-- name    : Tile_Construction_Chain_DelayBox
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:25:54.747382+00:00
-- url     : https://prove2.me/theorems/69ad8360-5bd6-4e49-ac98-c80e957b660f
-- title:
--   Tile.Construction.Chain.DelayBox
-- statement:
--   The DELAY stage in the leg frame of `Tile.Construction.Chain.Footprint`.
--
--   Definition layer of module `Tile.Construction.Chain.DelayBox` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/DelayBox.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_b2.hex_77.Def_Tile_Construction_Model_Scale
import Definitions.hex_a8.hex_ba.Def_Tile_Geometry_Position
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Data.List.Basic
import Init.Data.List.Lemmas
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
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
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
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Chain.DelayBox

open Tile.Geometry

/-- **The leg-local template cell** of a stage cell `c` of pass `g`, for a word of
length `L`: `(c.x + 32(L - 1), c.y - 17g, c.z)`.  In this frame the first LU of the
first pass is `(-1, 1, 1)` and pass `g` of the leg is the template at `(0, 17g, 0)`,
matching `Tile.Construction.Chain.RetentionHome.Leg.place` with `ox = px L`, `dz = 0`. -/
def dlyLocal (L g : ℕ) (c : Position 3) : Tile.Construction.Model.Scale.Pt :=
  (c 0 + 32 * ((L : ℤ) - 1), c 1 - 17 * (g : ℤ), c 2)

/-- **The exact box of a DELAY stage** in the leg frame:
`x ∈ [-3, 32L + 19]`, `y ∈ [-15, 25]`, `z ∈ [-3, 11]`. -/
def ExactBox (L : ℤ) (u : Tile.Construction.Model.Scale.Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * L + 19 ∧ -15 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -3 ≤ u.2.2 ∧ u.2.2 ≤ 11

section Pieces

end Pieces

section Rounds

end Rounds

section Sched

end Sched

end Tile.Construction.Chain.DelayBox


