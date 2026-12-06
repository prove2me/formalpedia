-- Prove2me | Definitions.hex_5f.hex_cd.Def_Tile_Construction_Prefix_StationCellBounds
-- name    : Tile_Construction_Prefix_StationCellBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:28:06.885604+00:00
-- url     : https://prove2.me/theorems/5fcd4db4-497a-439e-bf23-df597c33e9e0
-- title:
--   Tile.Construction.Prefix.StationCellBounds
-- statement:
--   Coordinate bounds of the odd Q6SER station cells.
--
--   Definition layer of module `Tile.Construction.Prefix.StationCellBounds` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StationCellBounds.lean

import Definitions.hex_8d.hex_a1.Def_Tile_Construction_Prefix_ProbeGuide_grp
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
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
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationCellBounds

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt)

/-- The coordinate facts of an odd Q6SER station cell `(x, y, z)`. -/
def Fits (x y z : ℤ) : Prop :=
  -1 ≤ y ∧ z ≤ 11 ∧ y ≤ 25 ∧ (19 ≤ y → -1 ≤ z → -1 ≤ x ∧ x ≤ 30) ∧ (25 ≤ y → z ≤ -2) ∧
    (13 ≤ y → y ≤ 21 → -2 ≤ z → z ≤ 0 → 2 ≤ x ∧ x ≤ 4 ∧ y ≤ 19) ∧ ¬(y = 18 ∧ z = 1)

/-- `Fits` for a position. -/
def CellFits (u : Position 3) : Prop := Fits (u 0) (u 1) (u 2)

/-- Every cell of a list fits. -/
def AllFits (L : List (Position 3)) : Prop := ∀ u ∈ L, CellFits u

/-- A sufficient condition, on the box from `f` to `b`, for all of its cells to fit. -/
def boxFitsB (f b : Pt) : Bool :=
  decide (-1 ≤ min f.2.1 b.2.1) && decide (max f.2.2 b.2.2 ≤ 11) && decide (max f.2.1 b.2.1 ≤ 25) &&
    (decide (max f.2.1 b.2.1 < 19) || decide (max f.2.2 b.2.2 < -1) ||
      (decide (-1 ≤ min f.1 b.1) && decide (max f.1 b.1 ≤ 30))) &&
    (decide (max f.2.1 b.2.1 < 25) || decide (max f.2.2 b.2.2 ≤ -2)) &&
    (decide (max f.2.1 b.2.1 < 13) || decide (21 < min f.2.1 b.2.1) ||
      decide (max f.2.2 b.2.2 < -2) || decide (0 < min f.2.2 b.2.2) ||
      (decide (2 ≤ min f.1 b.1) && decide (max f.1 b.1 ≤ 4) && decide (max f.2.1 b.2.1 ≤ 19))) &&
    (decide (max f.2.1 b.2.1 < 18) || decide (18 < min f.2.1 b.2.1) ||
      decide (max f.2.2 b.2.2 < 1) || decide (1 < min f.2.2 b.2.2))

end Tile.Construction.Prefix.StationCellBounds


