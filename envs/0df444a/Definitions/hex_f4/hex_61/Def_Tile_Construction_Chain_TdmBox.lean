-- Prove2me | Definitions.hex_f4.hex_61.Def_Tile_Construction_Chain_TdmBox
-- name    : Tile_Construction_Chain_TdmBox
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:05:56.446245+00:00
-- url     : https://prove2.me/theorems/f46192de-174f-40bf-b4a7-f64e2b407bc0
-- title:
--   Tile.Construction.Chain.TdmBox
-- statement:
--   A TDM pass lies in the R1 pass box.
--
--   Definition layer of module `Tile.Construction.Chain.TdmBox` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/TdmBox.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_0e.hex_c4.Def_Tile_Construction_Passes_Tdn_KCells
import Definitions.hex_e7.hex_39.Def_Tile_Construction_Chain_Footprint
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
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
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Chain.TdmBox

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero stationRunCells segRunCells fullCells)

open Tile.Geometry.Segments (InReg region_of_covers)

/-- The stations of a row: each bit with its suffix length (west to east). -/
def sufStations : List Bool → List (Bool × ℕ)
  | [] => []
  | b :: w => (b, w.length) :: sufStations w

theorem sufStations_lt : ∀ (v : List Bool), ∀ t ∈ sufStations v, t.2 < v.length
  | [], t, h => by simp [sufStations] at h
  | b :: w, t, h => by
      simp only [sufStations, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have := sufStations_lt w t h
        simp only [List.length_cons]; omega

/-- The station cells: the station of suffix length `m` at slot `m`. -/
def stationPart (p : Bool) (v : List Bool) (u : Position 3) : List (Position 3) :=
  (sufStations v).flatMap fun t => (stationCells p t.1).map fun c => cAt u (slot c t.2)

/-- The return prefix at slot `0`. -/
def prefixPart (p : Bool) (u : Position 3) : List (Position 3) :=
  (prefixCells p).map (cAt u)

/-- The return segments: the one of the station of suffix length `m` at slot
`n - m`, east iff `m = n`. -/
def segPart (p : Bool) (w v : List Bool) (u : Position 3) : List (Position 3) :=
  (sufStations v).flatMap fun t =>
    (segCells p (decide (t.2 = w.length))).map fun c => cAt u (slot c (w.length - t.2))

/-- The head, gate included, at slot `n`. -/
def headPart (p : Bool) (w : List Bool) (u : Position 3) : List (Position 3) :=
  (headCells p).map fun c => cAt u (slot c w.length)

/-- **The cells placed by a TDM pass** (any `TDM.j`, any mode) at parity `p`
over the word `b :: w` at base `u`, in placement order (the generator checks
this order tile for tile against `lift.lift_pass('tdm', ..)`). -/
def tdmSched (p b : Bool) (w : List Bool) (u : Position 3) : List (Position 3) :=
  stationPart p (b :: w) u ++ prefixPart p u ++ segPart p w (b :: w) u ++ headPart p w u

/-- **The leg-local frame of a TDM pass** over `b :: w` at base `u`: the first
LU goes to `(-1, 1, 1)`, the stations go east at pitch `32`. -/
def tdmLocal (w : List Bool) (u : Position 3) (q : Position 3) : Tile.Construction.Model.Scale.Pt :=
  (q 0 - u 0 + 32 * (w.length : ℤ), q 1 - u 1, q 2 - u 2)

theorem tdmLocal_cAt_slot (w : List Bool) (u : Position 3) (c : Cell) (k : ℕ) :
    tdmLocal w u (cAt u (slot c k)) =
      (c.1 - 32 * (k : ℤ) + 32 * (w.length : ℤ), c.2.1, c.2.2) := by
  simp only [tdmLocal, cAt, slot, Position.translate_apply, cellPos_zero, cellPos_one,
    cellPos_two, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The `y`/`z` part of the exact box, on a template cell. -/
def YZ (c : Cell) : Prop := -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 11

instance (c : Cell) : Decidable (YZ c) := by unfold YZ; infer_instance

theorem stationCells_yz : ∀ (p b : Bool), ∀ c ∈ stationCells p b, YZ c := by
  intro p b c hc
  have h := region_of_covers (stationCells_covers p b) (x0 := (-1000)) (x1 := 1000) (y0 := (-1))
    (y1 := 25) (z0 := (-8)) (z1 := 11)
    (by cases p <;> cases b <;> decide +kernel) c hc
  unfold InReg at h
  unfold YZ
  omega

theorem prefixCells_yz : ∀ (p : Bool), ∀ c ∈ prefixCells p, YZ c := by
  intro p c hc
  have h := region_of_covers (prefixCells_covers p) (x0 := (-1000)) (x1 := 1000) (y0 := (-1))
    (y1 := 25) (z0 := (-8)) (z1 := 11)
    (by cases p <;> decide +kernel) c hc
  unfold InReg at h
  unfold YZ
  omega

theorem segCells_yz : ∀ (p east : Bool), ∀ c ∈ segCells p east, YZ c := by
  intro p east c hc
  have h := region_of_covers (segCells_covers p east) (x0 := (-1000)) (x1 := 1000) (y0 := (-1))
    (y1 := 25) (z0 := (-8)) (z1 := 11)
    (by cases p <;> cases east <;> decide +kernel) c hc
  unfold InReg at h
  unfold YZ
  omega

theorem headCells_yz : ∀ (p : Bool), ∀ c ∈ headCells p, YZ c := by
  intro p c hc
  have h := region_of_covers (headCells_covers p) (x0 := (-1000)) (x1 := 1000) (y0 := (-1))
    (y1 := 25) (z0 := (-8)) (z1 := 11)
    (by cases p <;> decide +kernel) c hc
  unfold InReg at h
  unfold YZ
  omega

/-- The exact box of a TDM pass in its leg frame, `L = w.length + 1`. -/
def ExactBox (w : List Bool) (c : Tile.Construction.Model.Scale.Pt) : Prop :=
  -3 ≤ c.1 ∧ c.1 ≤ 32 * ((w.length : ℤ) + 1) ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧
    -8 ≤ c.2.2 ∧ c.2.2 ≤ 11

theorem exactBox_slot (w : List Bool) (u : Position 3) (c : Cell) (k : ℕ) (hyz : YZ c)
    (hx0 : -3 ≤ c.1 - 32 * (k : ℤ) + 32 * (w.length : ℤ))
    (hx1 : c.1 - 32 * (k : ℤ) + 32 * (w.length : ℤ) ≤ 32 * ((w.length : ℤ) + 1)) :
    ExactBox w (tdmLocal w u (cAt u (slot c k))) := by
  rw [tdmLocal_cAt_slot]
  obtain ⟨h1, h2, h3, h4⟩ := hyz
  exact ⟨hx0, hx1, h1, h2, h3, h4⟩

/-- **Every cell of a TDM pass lies in the exact box** `x ∈ [-3, 32L]`,
`y ∈ [-1, 25]`, `z ∈ [-8, 11]` of its leg frame: stations (slot `m ≤ n`,
template `x ∈ [-1,31]`), prefix (slot `0`, `x ∈ [31,32]`), segments (slot
`n - m`, `x ∈ [-1,32]`), head and gate (slot `n`, `x ∈ [-3,1]`). -/
theorem tdm_pass_box (p b : Bool) (w : List Bool) (u : Position 3) :
    ∀ q ∈ tdmSched p b w u, ExactBox w (tdmLocal w u q) := by
  intro q hq
  simp only [tdmSched, List.mem_append] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · -- stations
    simp only [stationPart, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨t, ht, c, hc, rfl⟩ := hq
    have hlt := sufStations_lt _ t ht
    simp only [List.length_cons] at hlt
    have hx := stationCells_extent p t.1 c hc
    apply exactBox_slot w u c _ (stationCells_yz p t.1 c hc) <;> omega
  · -- prefix
    simp only [prefixPart, List.mem_map] at hq
    obtain ⟨c, hc, rfl⟩ := hq
    have hx := prefixCells_x p c hc
    rw [← slot_zero c]
    apply exactBox_slot w u c _ (prefixCells_yz p c hc) <;> omega
  · -- segments
    simp only [segPart, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨t, ht, c, hc, rfl⟩ := hq
    have hlt := sufStations_lt _ t ht
    simp only [List.length_cons] at hlt
    have hx := segCells_x p _ c hc
    have hk : ((w.length - t.2 : ℕ) : ℤ) = (w.length : ℤ) - t.2 := by omega
    apply exactBox_slot w u c _ (segCells_yz p _ c hc) <;> omega
  · -- head, gate included
    simp only [headPart, List.mem_map] at hq
    obtain ⟨c, hc, rfl⟩ := hq
    have hx := headCells_x p c hc
    apply exactBox_slot w u c _ (headCells_yz p c hc) <;> omega

/-- **A TDM pass of the R5 word length lies in `Tile.Construction.Chain.Footprint.stdBox`** in
its leg frame. -/
theorem tdm_pass_stdBox (n : ℕ) (p b : Bool) (w : List Bool) (u : Position 3)
    (hn : (w.length : ℤ) + 1 = Tile.Construction.Chain.RetentionHome.Lz n) :
    ∀ q ∈ tdmSched p b w u, Tile.Construction.Chain.Footprint.stdBox n (tdmLocal w u q) := by
  intro q hq
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tdm_pass_box p b w u q hq
  unfold Tile.Construction.Chain.Footprint.stdBox
  rw [← hn]
  exact ⟨h1, h2, h3, h4, h5, by omega⟩

end Tile.Construction.Chain.TdmBox


