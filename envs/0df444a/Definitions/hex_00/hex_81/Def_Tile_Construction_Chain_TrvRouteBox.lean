-- Prove2me | Definitions.hex_00.hex_81.Def_Tile_Construction_Chain_TrvRouteBox
-- name    : Tile_Construction_Chain_TrvRouteBox
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:06:20.312443+00:00
-- url     : https://prove2.me/theorems/008132cd-3481-4718-b45c-adde3bba1348
-- title:
--   Tile.Construction.Chain.TrvRouteBox
-- statement:
--   The TRAVEL keyed return routes `TRVtdn{k}` lie in the R1 pass box.
--
--   Definition layer of module `Tile.Construction.Chain.TrvRouteBox` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/TrvRouteBox.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_77.hex_a3.Def_Tile_Construction_Passes_Tdn_TDNKCellsGenerated
import Definitions.hex_e7.hex_39.Def_Tile_Construction_Chain_Footprint
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Data.List.Basic
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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

namespace Tile.Construction.Chain.TrvRouteBox

open Tile.Construction.Passes.Tdn.TDNKGenerated

open Tile.Geometry.Segments (polyline covers_polyline InReg region_of_covers)

/-- The chains whose TRAVEL leg ends in a `TRVtdn{k}` route. -/
inductive Key
  | k0
  | k1
  | k3
  deriving DecidableEq

/-- The prefix of the route (reset tail and tail fork), station frame of the last station. -/
def preCells : List Tile.Construction.Model.Scale.Pt :=
    polyline (Rule.tailCorners 31 0 ++ [((31, 8, 5) : Tile.Construction.Model.Scale.Pt)])

/-- A return segment (`east`: the first one): lower path, west chain and middle fork. -/
def segCells (east : Bool) : List Tile.Construction.Model.Scale.Pt :=
  polyline (Rule.lowerCorners 31 0 east ++ [((-1, 8, 5) : Tile.Construction.Model.Scale.Pt)])

/-- The head (last tile the gate). -/
def headCells : List Tile.Construction.Model.Scale.Pt := polyline (Rule.headCorners (-1) 0)

/-- A cell moved by `d` along `x`. -/
def shiftX (d : ℤ) (c : Tile.Construction.Model.Scale.Pt) : Tile.Construction.Model.Scale.Pt :=
    (c.1 + d, c.2.1, c.2.2)

/-- **The keyed route of `L` stations in the leg frame**, in route order: prefix
and east segment at the last station, interior segments at slots `L-1, …, 1`, head. -/
def routeCells (L : ℕ) : List Tile.Construction.Model.Scale.Pt :=
  preCells.map (shiftX (32 * ((L : ℤ) - 1))) ++ (segCells true).map (shiftX (32 * ((L : ℤ) - 1))) ++
    (List.range (L - 1)).reverse.flatMap (fun i : ℕ =>
        (segCells false).map (shiftX (32 * (i : ℤ)))) ++
    headCells.map (shiftX 0)

theorem pre_box : ∀ c ∈ preCells, InReg 31 32 2 8 0 5 c :=
  region_of_covers (covers_polyline (Rule.tailCorners 31 0 ++
      [((31, 8, 5) : Tile.Construction.Model.Scale.Pt)]))
    (x0 := 31) (x1 := 32) (y0 := 2) (y1 := 8) (z0 := 0) (z1 := 5) (by decide +kernel)

theorem seg_box (east : Bool) : ∀ c ∈ segCells east, InReg (-1) 32 8 19 (-1) 9 c :=
  region_of_covers (covers_polyline (Rule.lowerCorners 31 0 east ++
      [((-1, 8, 5) : Tile.Construction.Model.Scale.Pt)]))
    (x0 := -1) (x1 := 32) (y0 := 8) (y1 := 19) (z0 := -1) (z1 := 9)
    (by cases east <;> decide +kernel)

theorem head_box : ∀ c ∈ headCells, InReg (-3) 1 8 25 (-1) 11 c :=
  region_of_covers (covers_polyline (Rule.headCorners (-1) 0))
    (x0 := -3) (x1 := 1) (y0 := 8) (y1 := 25) (z0 := -1) (z1 := 11) (by decide +kernel)

/-- The exact box of a route of `L` stations in the leg frame. -/
def RouteBox (L : ℤ) (c : Tile.Construction.Model.Scale.Pt) : Prop :=
  -3 ≤ c.1 ∧ c.1 ≤ 32 * L ∧ 2 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -1 ≤ c.2.2 ∧ c.2.2 ≤ 11

/-- **Every cell of the route of `L ≥ 1` stations lies in `[-3, 32L] × [2, 25] × [-1, 11]`**
in the leg frame. -/
theorem routeCells_tight (L : ℕ) (hL : 1 ≤ L) : ∀ c ∈ routeCells L, RouteBox L c := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pre_box e he
        simp only [RouteBox, shiftX]; omega
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := seg_box true e he
        simp only [RouteBox, shiftX]; omega
    · obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
      have hi' := List.mem_range.mp (List.mem_reverse.mp hi)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := seg_box false e he
      simp only [RouteBox, shiftX]; omega
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := head_box e he
    simp only [RouteBox, shiftX]; omega

/-- **The route of a word of `Lz n` symbols lies in the R1 pass box `stdBox n`** of the leg
frame. -/
theorem routeCells_stdBox (n : ℕ) (w : List Bool) (hL : (w.length : ℤ) =
    Tile.Construction.Chain.RetentionHome.Lz n) :
    ∀ c ∈ routeCells w.length, Tile.Construction.Chain.Footprint.stdBox n c := by
  have h1 := (Tile.Construction.Chain.Footprint.params n).2.2.2.2.2
  intro c hc
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := routeCells_tight w.length (by omega) c hc
  unfold Tile.Construction.Chain.Footprint.stdBox
  omega

end Tile.Construction.Chain.TrvRouteBox


