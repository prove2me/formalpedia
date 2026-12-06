-- Prove2me | Definitions.hex_73.hex_13.Def_Tile_Construction_Passes_Fup_Tables
-- name    : Tile_Construction_Passes_Fup_Tables
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:15:15.222495+00:00
-- url     : https://prove2.me/theorems/7313a8bb-39e9-4e79-bd07-3c21a979aad0
-- title:
--   Tile.Construction.Passes.Fup.Tables
-- statement:
--   FUP station tables for every state and parity (BOARD P11).
--
--   Definition layer of module `Tile.Construction.Passes.Fup.Tables` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/Tables.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_db.hex_68.Def_Tile_Construction_Passes_Fup_PieceGenerated
import Aesop.Search.Queue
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
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Tables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

/-- The zero-origin station template of state `FUP.(j+1)`, parity `p`
(`false` = `e`), reading bit `b`. -/
def stationTable (j : Fin 9) (p b : Bool) : List Entry :=
  match j.val, p, b with
  | 0, false, false => j1EStationB0
  | 0, false, true => j1EStationB1
  | 0, true, false => j1OStationB0
  | 0, true, true => j1OStationB1
  | 1, false, false => j2EStationB0
  | 1, false, true => j2EStationB1
  | 1, true, false => j2OStationB0
  | 1, true, true => j2OStationB1
  | 2, false, false => j3EStationB0
  | 2, false, true => j3EStationB1
  | 2, true, false => j3OStationB0
  | 2, true, true => j3OStationB1
  | 3, false, false => j4EStationB0
  | 3, false, true => j4EStationB1
  | 3, true, false => j4OStationB0
  | 3, true, true => j4OStationB1
  | 4, false, false => j5EStationB0
  | 4, false, true => j5EStationB1
  | 4, true, false => j5OStationB0
  | 4, true, true => j5OStationB1
  | 5, false, false => j6EStationB0
  | 5, false, true => j6EStationB1
  | 5, true, false => j6OStationB0
  | 5, true, true => j6OStationB1
  | 6, false, false => j7EStationB0
  | 6, false, true => j7EStationB1
  | 6, true, false => j7OStationB0
  | 6, true, true => j7OStationB1
  | 7, false, false => j8EStationB0
  | 7, false, true => j8EStationB1
  | 7, true, false => j8OStationB0
  | 7, true, true => j8OStationB1
  | 8, false, false => j9EStationB0
  | 8, false, true => j9EStationB1
  | 8, true, false => j9OStationB0
  | 8, true, true => j9OStationB1
  | _, _, _ => []

/-- The generated return piece `first` (`continue_tail` + fork) of state
`FUP.(j+1)`, parity `p`, in its own frame (anchored at the first return tile). -/
def firstTable (j : Fin 9) (p : Bool) : List Entry :=
  match j.val, p with
  | 0, false => j1EFirst
  | 0, true => j1OFirst
  | 1, false => j2EFirst
  | 1, true => j2OFirst
  | 2, false => j3EFirst
  | 2, true => j3OFirst
  | 3, false => j4EFirst
  | 3, true => j4OFirst
  | 4, false => j5EFirst
  | 4, true => j5OFirst
  | 5, false => j6EFirst
  | 5, true => j6OFirst
  | 6, false => j7EFirst
  | 6, true => j7OFirst
  | 7, false => j8EFirst
  | 7, true => j8OFirst
  | 8, false => j9EFirst
  | 8, true => j9OFirst
  | _, _ => []

/-- Stock row of the launch tile `(-1,1,1)` (the same for both bits). -/
def launchRow (j : Fin 9) (p : Bool) : ℕ :=
  match j.val, p with
  | 0, false => 0
  | 0, true => 433
  | 1, false => 876
  | 1, true => 1309
  | 2, false => 1752
  | 2, true => 2185
  | 3, false => 2628
  | 3, true => 3061
  | 4, false => 3504
  | 4, true => 3937
  | 5, false => 4380
  | 5, true => 4813
  | 6, false => 5256
  | 6, true => 5689
  | 7, false => 6132
  | 7, true => 6565
  | 8, false => 7008
  | 8, true => 7441
  | _, _ => 0

/-- Stock row of the first tile of the pass's own return route. -/
def resetRow (j : Fin 9) (p : Bool) : ℕ :=
  match j.val, p with
  | 0, false => 208
  | 0, true => 651
  | 1, false => 1084
  | 1, true => 1527
  | 2, false => 1960
  | 2, true => 2403
  | 3, false => 2836
  | 3, true => 3279
  | 4, false => 3712
  | 4, true => 4155
  | 5, false => 4588
  | 5, true => 5031
  | 6, false => 5464
  | 6, true => 5907
  | 7, false => 6340
  | 7, true => 6783
  | 8, false => 7216
  | 8, true => 7659
  | _, _ => 0

/-- The exit move (checked, not placed): nonfinal = the next station's launch,
final = the first tile of the return route. -/
def exitTable (j : Fin 9) (p final : Bool) : Entry :=
  if final then (31, 2, 0, resetRow j p) else (31, 1, 1, launchRow j p)

end Tile.Construction.Passes.Fup.Tables


