-- Prove2me | Definitions.hex_97.hex_83.Def_Tile_Construction_Chain_LiftOutBox
-- name    : Tile_Construction_Chain_LiftOutBox
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:56:18.23944+00:00
-- url     : https://prove2.me/theorems/978372ec-cc27-5ec8-8da5-c0786276b0c6
-- title:
--   Tile.Construction.Chain.LiftOutBox
-- statement:
--   The OUT and LIFT legs of the R5 output chains lie in the R1 pass box.
--
--   Definition layer of module `Tile.Construction.Chain.LiftOutBox` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/LiftOutBox.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_43.hex_fe.Def_Tile_Construction_Select_BF3eOut_part2
import Definitions.hex_4f.hex_38.Def_Tile_Construction_Select_BF2oOut_part2
import Definitions.hex_67.hex_5c.Def_Tile_Construction_Select_BF2eOut_part2
import Definitions.hex_89.hex_04.Def_Tile_Construction_Select_BF1eOut_part2

set_option autoImplicit false

namespace Tile.Construction.Chain.LiftOutBox

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Choice

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Model.Scale (Pt)

/-- A piece cell moved `d` along `x`. -/
def sx (d : ℤ) (c : Pt) : Pt := (c.1 + d, c.2.1, c.2.2)

/-- The stations of a pass: station `i` (from the west) with shape `(b, b')`
has the template `st b b'` moved `32 i` east. -/
def stations (st : Bool → Bool → List Pt) : ℕ → List (Bool × Bool) → List Pt
  | _, [] => []
  | i, sh :: t => (st sh.1 sh.2).map (sx (32 * (i : ℤ))) ++ stations st (i + 1) t

/-- The keyed return of a pass over `n` stations: `pre` and the east segment at
`32 n - 1`, the west segments at `32 jj - 1` (`jj = n - 1, …, 1`), the head at
`-1` (`lift.keyed_route`). -/
def route (pre segE segW head : List Pt) (n : ℕ) : List Pt :=
  pre.map (sx (32 * (n : ℤ) - 1)) ++ segE.map (sx (32 * (n : ℤ) - 1)) ++
    ((List.range (n - 1)).reverse.flatMap fun (k : ℕ) => segW.map (sx (32 * ((k : ℤ) + 1) - 1))) ++
    head.map (sx (-1))

theorem mem_stations {st : Bool → Bool → List Pt} :
    ∀ (i : ℕ) (sh : List (Bool × Bool)) (c : Pt), c ∈ stations st i sh →
      ∃ k : ℕ, i ≤ k ∧ k < i + sh.length ∧ ∃ b b' : Bool, ∃ c0 ∈ st b b', c = sx (32 * (k : ℤ)) c0
  | _, [], c, h => by simp [stations] at h
  | i, sh :: t, c, h => by
      rw [stations, List.mem_append, List.mem_map] at h
      rcases h with ⟨c0, h0, rfl⟩ | h
      · exact ⟨i, le_rfl, by simp, sh.1, sh.2, c0, h0, rfl⟩
      · obtain ⟨k, h1, h2, b, b', c0, h0, rfl⟩ := mem_stations (i + 1) t c h
        exact ⟨k, by omega, by simp only [List.length_cons]; omega, b, b', c0, h0, rfl⟩

theorem mem_route {pre segE segW head : List Pt} {n : ℕ} {c : Pt}
    (h : c ∈ route pre segE segW head n) :
    (∃ c0 ∈ pre, c = sx (32 * (n : ℤ) - 1) c0) ∨ (∃ c0 ∈ segE, c = sx (32 * (n : ℤ) - 1) c0) ∨
      (∃ k : ℕ, k + 1 < n ∧ ∃ c0 ∈ segW, c = sx (32 * ((k : ℤ) + 1) - 1) c0) ∨
      (∃ c0 ∈ head, c = sx (-1) c0) := by
  unfold route at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp h
        exact Or.inl ⟨c0, h0, rfl⟩
      · obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp h
        exact Or.inr (Or.inl ⟨c0, h0, rfl⟩)
    · obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp h
      obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp h
      have hk' := List.mem_range.mp (List.mem_reverse.mp hk)
      exact Or.inr (Or.inr (Or.inl ⟨k, by omega, c0, h0, rfl⟩))
  · obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp h
    exact Or.inr (Or.inr (Or.inr ⟨c0, h0, rfl⟩))

/-- A cell in the box `[x0, x1] × [y0, y1] × [z0, z1]`. -/
def inB (x0 x1 y0 y1 z0 z1 : ℤ) (c : Pt) : Bool :=
  decide (x0 ≤ c.1) && decide (c.1 ≤ x1) && decide (y0 ≤ c.2.1) && decide (c.2.1 ≤ y1) &&
    decide (z0 ≤ c.2.2) && decide (c.2.2 ≤ z1)

theorem inB_iff {x0 x1 y0 y1 z0 z1 : ℤ} {c : Pt} :
    inB x0 x1 y0 y1 z0 z1 c = true ↔
      x0 ≤ c.1 ∧ c.1 ≤ x1 ∧ y0 ≤ c.2.1 ∧ c.2.1 ≤ y1 ∧ z0 ≤ c.2.2 ∧ c.2.2 ≤ z1 := by
  simp [inB, and_assoc]

theorem of_all {l : List Pt} {x0 x1 y0 y1 z0 z1 : ℤ} (h : l.all (inB x0 x1 y0 y1 z0 z1) = true)
    {c : Pt} (hc : c ∈ l) :
    x0 ≤ c.1 ∧ c.1 ≤ x1 ∧ y0 ≤ c.2.1 ∧ c.2.1 ≤ y1 ∧ z0 ≤ c.2.2 ∧ c.2.2 ≤ z1 :=
  inB_iff.mp (List.all_eq_true.mp h c hc)

/-- The LIFT station template of parity `odd`, read bit `b`, written bit `b'`: the polyline
through the station corners sheared `+7` (`Tile.Construction.Chain.ShearRule.stationTurnsD 7`). -/
def liftSt (odd : Bool) (b b' : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline (Tile.Construction.Chain.ShearRule.stationTurnsD 7 odd b b')

def liftPre (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline
    (Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.tailCorners 0 0 ++ [((0, 8, 5) : Pt)])

def liftSegE (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline (Tile.Construction.Chain.ShearRule.segTurnsD 0 7 true)

def liftSegW (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline (Tile.Construction.Chain.ShearRule.segTurnsD 0 7 false)

def liftHead (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline (Tile.Construction.Chain.ShearRule.headTurnsD 0 7)

/-- **One LIFT pass** (`LIFT_1`, `LIFT_2` or `LIFT_3`) over the station shapes
`sh` (read bit, written bit), in the leg frame: stations, then the keyed return,
sheared `+7` (`lift_r5.lift_pass('lft', j, ..)`; `R5LiftOutNumericBridge` proves that the pieces
are the former generated tables). -/
def liftPass (odd : Bool) (sh : List (Bool × Bool)) : List Pt :=
  stations (liftSt odd) 0 sh ++ route (liftPre odd) (liftSegE odd) (liftSegW odd) (liftHead odd)
      sh.length

/-- A polyline lies in a box when its segment boxes do (a test on the corners). -/
theorem all_inB_polyline {xs : List Pt} {x0 x1 y0 y1 z0 z1 : ℤ}
    (h : ∀ bx ∈ Tile.Geometry.Segments.pieceBoxes xs,
      Tile.Geometry.Segments.BoxIn x0 x1 y0 y1 z0 z1 bx) :
    (Tile.Geometry.Segments.polyline xs).all (inB x0 x1 y0 y1 z0 z1) = true := by
  refine List.all_eq_true.mpr fun c hc => inB_iff.mpr ?_
  have := Tile.Geometry.Segments.region_of_covers (Tile.Geometry.Segments.covers_polyline xs) h c hc
  unfold Tile.Geometry.Segments.InReg at this
  exact this

/-- Local piece extents (both parities), read off the corners. -/
theorem liftSt_box : ∀ odd b b' : Bool, (liftSt odd b b').all (inB (-1) 31 (-1) 20 0 10) =
    true := by
  intro odd b b'
  exact all_inB_polyline (by cases odd <;> cases b <;> cases b' <;> decide +kernel)

theorem liftPre_box : ∀ odd : Bool, (liftPre odd).all (inB 0 1 2 8 0 5) = true :=
  fun _ => all_inB_polyline (by decide +kernel)

theorem liftSegE_box : ∀ odd : Bool, (liftSegE odd).all (inB (-32) 1 8 18 (-1) 16) = true :=
  fun _ => all_inB_polyline (by decide +kernel)

theorem liftSegW_box : ∀ odd : Bool, (liftSegW odd).all (inB (-32) 0 8 19 (-1) 16) = true :=
  fun _ => all_inB_polyline (by decide +kernel)

theorem liftHead_box : ∀ odd : Bool, (liftHead odd).all (inB (-2) 2 8 25 6 18) = true :=
  fun _ => all_inB_polyline (by decide +kernel)

/-- The tight box of a pass over `n` stations: `[-3, 32n] × [y0, y1] × [z0, z1]`. -/
def Tight (n : ℕ) (y0 y1 z0 z1 : ℤ) (c : Pt) : Prop :=
  -3 ≤ c.1 ∧ c.1 ≤ 32 * (n : ℤ) ∧ y0 ≤ c.2.1 ∧ c.2.1 ≤ y1 ∧ z0 ≤ c.2.2 ∧ c.2.2 ≤ z1

/-- The route of a pass over `n ≥ 1` stations lies in `[-3, 32n]` along `x`
when its pieces have the local `x` extents of the generated tables. -/
theorem route_tight {pre segE segW head : List Pt} {n : ℕ} (hn : 1 ≤ n) {y0 y1 z0 z1 : ℤ}
    (hpre : pre.all (inB 0 1 y0 y1 z0 z1) = true)
    (hsegE : segE.all (inB (-32) 1 y0 y1 z0 z1) = true)
    (hsegW : segW.all (inB (-32) 0 y0 y1 z0 z1) = true)
    (hhead : head.all (inB (-2) 2 y0 y1 z0 z1) = true) :
    ∀ c ∈ route pre segE segW head n, Tight n y0 y1 z0 z1 c := by
  intro c hc
  rcases mem_route hc with ⟨c0, h0, rfl⟩ | ⟨c0, h0, rfl⟩ | ⟨k, hk, c0, h0, rfl⟩ | ⟨c0, h0, rfl⟩
  · have := of_all hpre h0; simp only [Tight, sx]; omega
  · have := of_all hsegE h0; simp only [Tight, sx]; omega
  · have := of_all hsegW h0; simp only [Tight, sx]; omega
  · have := of_all hhead h0; simp only [Tight, sx]; omega

theorem inB_mono {l : List Pt} {x0 x1 y0 y1 z0 z1 x0' x1' y0' y1' z0' z1' : ℤ}
    (h : l.all (inB x0 x1 y0 y1 z0 z1) = true) (hx0 : x0' ≤ x0) (hx1 : x1 ≤ x1')
    (hy0 : y0' ≤ y0) (hy1 : y1 ≤ y1') (hz0 : z0' ≤ z0) (hz1 : z1 ≤ z1') :
    l.all (inB x0' x1' y0' y1' z0' z1') = true := by
  rw [List.all_eq_true] at h ⊢
  intro c hc
  have := inB_iff.mp (h c hc)
  exact inB_iff.mpr (by omega)

/-- **Every cell of a LIFT pass over `n ≥ 1` stations lies in
`[-3, 32n] × [-1, 25] × [-1, 18]`** (the leg frame). -/
theorem lift_pass_tight (odd : Bool) (sh : List (Bool × Bool)) (hn : sh ≠ []) :
    ∀ c ∈ liftPass odd sh, Tight sh.length (-1) 25 (-1) 18 c := by
  have hn1 : 1 ≤ sh.length := List.length_pos_iff.mpr hn
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨k, -, hk, b, b', c0, h0, rfl⟩ := mem_stations 0 sh c hc
    have := of_all (liftSt_box odd b b') h0
    simp only [Tight, sx]; omega
  · exact route_tight hn1
      (inB_mono (liftPre_box odd) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
          (by norm_num))
      (inB_mono (liftSegE_box odd) le_rfl le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num))
      (inB_mono (liftSegW_box odd) le_rfl le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num))
      (inB_mono (liftHead_box odd) le_rfl le_rfl (by norm_num) le_rfl (by norm_num) le_rfl) c hc

/-- **A LIFT pass (`LIFT_1`, `LIFT_2`, `LIFT_3`) over a word of `Lz n` stations
lies in `Tile.Construction.Chain.Footprint.stdBox n`** in its leg frame. -/
theorem lift_pass_stdBox (n : ℕ) (odd : Bool) (sh : List (Bool × Bool))
    (hL : (sh.length : ℤ) = Tile.Construction.Chain.RetentionHome.Lz n) :
    ∀ c ∈ liftPass odd sh, Tile.Construction.Chain.Footprint.stdBox n c := by
  have hL1 := (Tile.Construction.Chain.Footprint.params n).2.2.2.2.2
  have hn : sh ≠ [] := by
    intro h; rw [h] at hL; simp at hL; omega
  intro c hc
  have := lift_pass_tight odd sh hn c hc
  unfold Tight at this
  unfold Tile.Construction.Chain.Footprint.stdBox
  rw [← hL]
  omega

def outPre (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline
    (Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.tailCorners 0 0 ++ [((0, 8, 5) : Pt)])

def outSegE (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline
    (Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.lowerCorners 0 0 true ++ [((-32, 8, 5) : Pt)])

def outSegW (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline
    (Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.lowerCorners 0 0 false ++ [((-32, 8, 5) : Pt)])

def outHead (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline (Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.headCorners 0 0)

/-- **OUT's `bterm` return** over `n` stations, in the leg frame
(`cbp_stock.keyed_route(M, pi, 'bterm', 32n - 1, 0, 0, n)`, generator-checked
for `n = 1 .. 8`; unsheared). -/
def outRoute (odd : Bool) (n : ℕ) : List Pt :=
  route (outPre odd) (outSegE odd) (outSegW odd) (outHead odd) n

/-- The data of the eight certified BF tables (sides `0..3`, parities `e`, `o`). -/
def bfData : List Data :=
  [Tile.Construction.Select.Select.BF.data, Tile.Construction.Select.Select.BF0o.data,
      Tile.Construction.Select.Select.BF1e.data,
    Tile.Construction.Select.Select.BF1o.data, Tile.Construction.Select.Select.BF2e.data,
        Tile.Construction.Select.Select.BF2o.data,
    Tile.Construction.Select.Select.BF3e.data, Tile.Construction.Select.Select.BF3o.data]

/-- The eight certified OUT tables. -/
def outTables : List Tile.Construction.Select.Select.BFOutTable :=
  [Tile.Construction.Select.Select.BF.outTable, Tile.Construction.Select.Select.BF0o.outTable,
      Tile.Construction.Select.Select.BF1e.outTable,
    Tile.Construction.Select.Select.BF1o.outTable, Tile.Construction.Select.Select.BF2e.outTable,
        Tile.Construction.Select.Select.BF2o.outTable,
    Tile.Construction.Select.Select.BF3e.outTable, Tile.Construction.Select.Select.BF3o.outTable]

/-- The slot box of a BF station, and a slot at `y = -1` in both shapes reading `0`. -/
def slotsBoxB (D : Data) : Bool :=
  [false, true].all fun b => [false, true].all fun bp => (D.slots b bp).all fun x =>
    decide (-1 ≤ x.1 0) && decide (x.1 0 ≤ 31) && decide (-1 ≤ x.1 1) && decide (x.1 1 ≤ 20) &&
      decide (0 ≤ x.1 2) && decide (x.1 2 ≤ 7)

def slotsYm1B (D : Data) : Bool :=
  [false, true].all fun bp => (D.slots false bp).any fun x => decide (x.1 1 = -1)

/-- **The leg frame of a pass of `L` symbols**: the driver frame (last station
at the origin, stations 32 apart towards `-x`) moved `32 (L - 1)` along `x`. -/
def legLocal (L : ℕ) (q : Position 3) : Pt := (q 0 + 32 * ((L : ℤ) - 1), q 1, q 2)

/-- **The OUT pass**: the leg-frame cells of the BF stations (every entry of
`passSchedule s w`) and of the `bterm` return of parity `odd`. -/
def outPassCells (D : Data) (odd : Bool) (s : Fin D.n) (w : List (Bool × Bool)) : List Pt :=
  (D.driver.passSchedule s w).map (fun e => legLocal w.length e.1.1) ++ outRoute odd w.length

end Tile.Construction.Chain.LiftOutBox


