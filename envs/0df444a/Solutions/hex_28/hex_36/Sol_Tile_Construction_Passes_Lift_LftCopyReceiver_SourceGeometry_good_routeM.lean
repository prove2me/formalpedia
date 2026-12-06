-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry.good_routeM
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:34:38.123475+00:00
-- url     : https://prove2.me/submissions/77807b0b-e79f-4fae-b545-464354bc521f

import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

/-- Neighbours are unit steps. -/
theorem nbr_P (c : Pt) (d : Direction 3) : nbr (P c) d = P (mv c d) := by
  obtain ⟨a, s⟩ := d
  funext i
  simp only [nbr, Position.translate, Direction.step, P, mv, dv]
  fin_cases a <;> cases s <;> fin_cases i <;>
    simp [AxisSign.coefficient, add_comm]

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteJBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Route (point prior)

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

end Mirror

section Shear

variable (base : LR → String)

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

/-- The block route checks, kernel-checked on the five fixed blocks. -/
theorem routeOK_true : routeOK = true := by decide +kernel

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem headE_mem {L : List EntR} (h : ∀ x ∈ L, x ∈ allE) : headE L ∈ allE := by
  cases L with
  | nil => exact luE_mem
  | cons x L => exact h x (by simp)

theorem sub_allE : (∀ x ∈ eT, x ∈ allE) ∧ (∀ x ∈ eLo true, x ∈ allE) ∧
    (∀ x ∈ eLo false, x ∈ allE) ∧ (∀ x ∈ eW, x ∈ allE) ∧ (∀ x ∈ eH, x ∈ allE) := by
  simp only [allE, List.mem_append, List.mem_singleton]
  exact ⟨fun x h => by simp [h], fun x h => by simp [h], fun x h => by simp [h],
    fun x h => by simp [h], fun x h => by simp [h]⟩

end RouteRef

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

theorem GoodRoute.mono {B B' : Finset (Position 3)} (hB : B ⊆ B') :
    ∀ (pred : Position 3) (ms : List (PhysicalMove 3 L)),
      GoodRoute S B pred ms → GoodRoute S B' pred ms
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, a :: b :: rest, ⟨⟨out, h1, h2, h3⟩, hr⟩ =>
    ⟨⟨out, h1, h2, fun e he => (h3 e he).imp_right (Or.imp_left (fun h => hB h))⟩,
      GoodRoute.mono hB a.1 (b :: rest) hr⟩

/-- **Good routes glue at a shared move**: a good route ending in `b`, and a
good route starting at `b` behind the last cell of the first, form one. -/
theorem GoodRoute.append {B : Finset (Position 3)} :
    ∀ (A : List (PhysicalMove 3 L)) (pred q : Position 3) (b : PhysicalMove 3 L)
      (C : List (PhysicalMove 3 L)),
      GoodRoute S B pred (A ++ [b]) → GoodRoute S B q (b :: C) →
      (A = [] → q = pred) → (∀ A0 x, A = A0 ++ [x] → q = x.1) →
      GoodRoute S B pred (A ++ b :: C)
  | [], _, q, b, C, _, h2, hq, _ => by
    rw [hq rfl] at h2; exact h2
  | [a], _, q, b, C, h1, h2, _, hl => by
    have hq := hl [] a rfl
    subst hq
    exact ⟨h1.1, h2⟩
  | a :: a' :: A, pred, q, b, C, h1, h2, _, hl => by
    refine ⟨h1.1, ?_⟩
    have := GoodRoute.append (a' :: A) a.1 q b C h1.2 h2 (by simp) (by
      intro A0 x hA
      exact hl (a :: A0) x (by rw [hA]; rfl))
    exact this

end Good

theorem mv_add (c s : Pt) (d : Direction 3) : mv (c + s) d = mv c d + s := by
  simp only [mv]; abel

theorem blk_sub {s : Pt} {Bl : List Pt} {B : Finset (Position 3)}
    (h : ∀ c ∈ Bl, P (c + s) ∈ B) : blk s Bl ⊆ B := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact h c hc

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove tx lastOf)

section Translate

open Tile.Construction.Passes.Fan.StructuralGuide (toward axisSegment polyline)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints lowerCorners)

end Translate

section Blocks

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown)

variable (p : Parity) (k : RouteKey)

end Blocks

section LocalRoute

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves)

end LocalRoute

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P nbr_P mv_add blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute GoodRoute.mono GoodRoute.append blk_sub)

variable {L' : Type} [DecidableEq L']

theorem mem_BR {n : ℕ} {c : Pt} (h : c ∈ blockersR n) : P c ∈ BR n :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem glue {S : System 3 L'} {B : Finset (Position 3)} (L : List EntR)
    (f : EntR → PhysicalMove 3 L') (pred : Position 3) (b : PhysicalMove 3 L')
    (C : List (PhysicalMove 3 L')) (c : Pt) (hL : L.getLast?.map EntR.c = some c)
    (h1 : GoodRoute S B pred (L.map f ++ [b]))
    (h2 : ∀ en, L.getLast? = some en → en.c = c → GoodRoute S B (f en).1 (b :: C)) :
    GoodRoute S B pred (L.map f ++ b :: C) := by
  cases hl : L.getLast? with
  | none => rw [hl] at hL; simp at hL
  | some en =>
    have hc : en.c = c := by rw [hl] at hL; simpa using hL
    refine GoodRoute.append _ pred (f en).1 b C h1 (h2 en hl hc) (fun h => ?_) (fun A0 x hx => ?_)
    · have : L = [] := by simpa using h
      subst this; simp at hl
    · have hne : L ≠ [] := by rintro rfl; simp at hl
      rw [← List.dropLast_append_getLast hne, List.map_append, List.map_singleton] at hx
      have := (List.append_inj' hx rfl).2
      simp only [List.cons.injEq, and_true] at this
      rw [← this]
      rw [List.getLast?_eq_some_getLast hne] at hl
      simp only [Option.some.injEq] at hl
      rw [hl]

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

theorem guide_shift (m : ℕ) (hm : 1 ≤ m) : ((-1, 8, 6) : Pt) + sh32 (m : ℤ) = guideC (m - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [guideC, sh32, Nat.add_sub_cancel, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem guide_shift' (n : ℕ) (hn : 1 ≤ n) :
    ((31, 8, 6) : Pt) + sh32 ((n : ℤ) - 1) = guideC (n - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  simp only [guideC, sh32, Nat.add_sub_cancel, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem pt_shift (a b : Pt) (i j : ℤ) (h1 : a.1 + 32 * i = b.1 + 32 * j) (h2 : a.2 = b.2) :
    a + sh32 i = b + sh32 j := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [sh32, Prod.mk_add_mk, Prod.mk.injEq] at h2 ⊢
  exact ⟨h1, by rw [h2]⟩

omit [DecidableEq L'] in
theorem mvS_shE {M : PhysicalTile 3 LR → PhysicalTile 3 L'} (en : EntR) (m : ℤ) :
    mvS M (sh32 m) (shE (-32) en) = mvS M (sh32 (m - 1)) en := by
  simp only [mvS, shE]
  congr 2
  apply pt_shift <;> simp; ring

omit [DecidableEq L'] in
theorem segG_succ (lo : Bool → List EntR) (w : List EntR)
    (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n m : ℕ) :
    segG lo w M n (m + 1) =
      (lo (decide (m + 1 = n)) ++ w).map (mvS M (sh32 (m : ℤ))) ++ segG lo w M n m := by
  simp [segG, List.range_succ, List.reverse_append]

omit [DecidableEq L'] in
theorem map_cons_head (g : EntR → PhysicalMove 3 L') (L : List EntR) (hL : L ≠ [])
    (R : List (PhysicalMove 3 L')) : L.map g ++ R = g (headE L) :: (L.tail.map g ++ R) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons x L => rfl

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

theorem good_segG : ∀ m, m ≤ n →
    GoodRoute S (BR n) (P ((31, 8, 5) + sh32 ((m : ℤ) - 1)))
      (segG lo w M n m ++ (h ++ [lu]).map (mvS M (sh32 0)))
  | 0, _ => by
    have he : ((31, 8, 5) : Pt) + sh32 (((0 : ℕ) : ℤ) - 1) = (-1, 8, 5) + sh32 0 := by
      apply pt_shift <;> simp
    simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
      List.map_append, List.map_singleton, he]
    exact hH
  | m + 1, hm => by
    have ih := good_segG m (by omega)
    have hpred : ((31, 8, 5) : Pt) + sh32 (((m + 1 : ℕ) : ℤ) - 1) = (31, 8, 5) + sh32 (m : ℤ) := by
      apply pt_shift <;> simp
    rw [segG_succ, List.map_append, List.append_assoc, List.append_assoc, hpred,
      map_cons_head _ w nW]
    refine glue (lo _) _ _ _ _ (30, 8, 5) (eLo _) (hLo _ _) ?_
    intro en _ hc
    rw [show (mvS M (sh32 (m : ℤ)) en).1 = P ((30, 8, 5) + sh32 (m : ℤ)) by simp [mvS, hc],
      ← map_cons_head _ w nW]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
        Nat.cast_zero, List.map_append]
      rw [map_cons_head _ h nH]
      refine glue w _ _ _ _ (-1, 8, 5) eWl hWl ?_
      intro en' _ hc'
      have := good_segG 0 (by omega)
      simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
        List.map_append] at this
      rw [map_cons_head _ h nH] at this
      have he : ((31, 8, 5) : Pt) + sh32 (((0 : ℕ) : ℤ) - 1) = (-1, 8, 5) + sh32 0 := by
        apply pt_shift <;> simp
      rw [show (mvS M (sh32 0) en').1 = P ((-1, 8, 5) + sh32 0) by simp [mvS, hc'], ← he]
      exact this
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hf' : decide (m' + 1 = n) = false := by simp; omega
      rw [segG_succ, hf', List.map_append, List.append_assoc,
        map_cons_head _ (lo false) (nLo false)]
      have hW := hWc (m' + 1) (by omega) (by omega)
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hW
      refine glue w _ _ _ _ (-1, 8, 5) eWl hW ?_
      intro en' _ hc'
      have := ih
      rw [segG_succ, hf', List.map_append, List.append_assoc, List.append_assoc,
        map_cons_head _ (lo false) (nLo false)] at this
      have he : ((31, 8, 5) : Pt) + sh32 (((m' + 1 : ℕ) : ℤ) - 1) =
          (-1, 8, 5) + sh32 ((m' + 1 : ℕ) : ℤ) := by
        apply pt_shift <;> simp; ring
      rw [show (mvS M (sh32 ((m' + 1 : ℕ) : ℤ)) en').1 = P ((-1, 8, 5) + sh32 ((m' + 1 : ℕ) : ℤ))
        by simp [mvS, hc'], ← he]
      simpa only [List.append_assoc, List.append_eq] using this

end Generic

/-- Fixed facts about the block ends. -/
theorem ends_facts :
    eT.getLast?.map EntR.c = some (31, 8, 5) ∧
    (eLo true).getLast?.map EntR.c = some (30, 8, 5) ∧
    (eLo false).getLast?.map EntR.c = some (30, 8, 5) ∧
    eW.getLast?.map EntR.c = some (-1, 8, 5) ∧
    eW ≠ [] ∧ eH ≠ [] ∧ eLo true ≠ [] ∧ eLo false ≠ [] := by
  have h : eT.getLast?.map EntR.c = some (31, 8, 5) ∧
    (eLo true).getLast?.map EntR.c = some (30, 8, 5) ∧
    (eLo false).getLast?.map EntR.c = some (30, 8, 5) ∧
    eW.getLast?.map EntR.c = some (-1, 8, 5) ∧
    eW.isEmpty = false ∧ eH.isEmpty = false ∧ (eLo true).isEmpty = false ∧
    (eLo false).isEmpty = false := by decide +kernel
  simp only [List.isEmpty_eq_false_iff] at h
  exact h

theorem block_facts : blockCk [(31, 8, 6)] (headE (eLo true)) (31, 1, 0) eT = true ∧
    blockCk [] (headE eW) (31, 8, 5) (eLo true) = true ∧
    blockCk [] (headE eW) (31, 8, 5) (eLo false) = true ∧
    blockCk [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (30, 8, 5) eW = true ∧
    blockCk [(-1, 8, 4)] (headE eH) (30, 8, 5) eW = true ∧
    blockCk [] luE (-1, 8, 5) eH = true := by
  have h := routeOK_true
  simp only [routeOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Source

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (P3)

end Source

section Run

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (ents Ent liftDriver t0Tile exitTile exitCell GLab tag)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Geometry.Segments (pieceBoxes Covers ClipApart InBox)

open Tile.Geometry.Shear (shear shearBoxes)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

variable {L' : Type} [DecidableEq L']

end Run

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Lift.Lft1RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR EntR allE eT eLo eW eH annotateR tagR dirR recvR inLabR spellR routeR txR TR LoR WR HR luE)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

theorem annotateR_mem : ∀ (pr : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR),
    ∀ en ∈ annotateR pr L, ∃ m ∈ L, en.t = m.2
  | _, [], en, hen => by simp [annotateR] at hen
  | pr, a :: rest, en, hen => by
    rcases List.mem_cons.mp hen with rfl | hen
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨m, hm, he⟩ := annotateR_mem _ rest en hen
      exact ⟨m, List.mem_cons_of_mem _ hm, he⟩

end Tile.Construction.Passes.Lift.Lft1RouteOrient



end

-- source: Tile.Construction.Passes.Lift.LftCopyReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.PaintLiftStock (copyRef)

theorem route_witness (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ actualE) :
    ∃ m ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.routeR 2, m.2 = en.t := by
  have h2 : Tile.Construction.Passes.Lift.Lift1RouteJ.routeR 2 =
      Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
          (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32) ++
      ((Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32) ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
            Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
            (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 0)) ++
      Tile.Construction.Passes.Lift.Lift1RouteJ.HR := by
    simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.routeR, List.range_succ, List.range_zero,
        List.nil_append,
      List.reverse_cons, List.reverse_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  simp only [actualE, List.mem_append] at hen
  rcases hen with (((h | h) | h) | h) | h
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 0 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    exact ⟨m, by rw [h2]; exact List.mem_append_right _ hm, same.symm⟩

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.Construction.Passes.Lift.LftCopyGrammar

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore

namespace Z10Source

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10Source

end Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Travel.TrvStationOrient (rot)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P blk GoodRoute nbr_P mv_add mem_dirs blk_sub)

open SourceMembership (actualE)

variable {L' : Type} [DecidableEq L']

theorem actual_all (en : EntR) (member : en ∈ actualE) : en ∈ allE := by
  simp only [actualE, allE, List.mem_append] at *
  tauto

/-- Original block checking needs receiving and blank-face laws only for
emitted producer entries. The final target may be the real complete LU;
no outgoing or blank-face law is imposed on that terminal tile. -/
theorem block_good (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (Bl : List Pt) (nx : EntR) (s : Pt)
    (hout : ∀ en ∈ actualE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ actualE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (hnx : ∃ n ∈ allE, n.t = nx.t ∧ n.ind = nx.ind) :
    ∀ (pred : Pt) (L : List EntR), (∀ x ∈ L, x ∈ actualE) → blockCk Bl nx pred L = true →
      GoodRoute S (blk s Bl) (P (pred + s)) (L.map (mvS M s) ++ [mvS M s nx])
  | _, [], _, _ => trivial
  | pred, [en], hsub, h => by
    have hen := hsub en (by simp)
    obtain ⟨n, hn, hnt, hni⟩ := hnx
    simp only [blockCk, stepR, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩ := h
    have hl : inLabR nx = inLabR n := by simp [inLabR, hnt, hni]
    refine ⟨⟨nx.ind.opposite, ?_, ?_, fun e he => ?_⟩, trivial⟩
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, mvS]
      rw [nbr_P, mv_add, hmv]
    · simp only [mvS]
      rw [← hni, ← hnt]
      exact hout en hen n hn (by rw [hni]; exact hne) (by rw [hni, hlab, hl])
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_iff_mem] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; simp only [mvS]; rw [nbr_P, mv_add, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        simp only [mvS]
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h6)
  | pred, en :: en' :: rest, hsub, h => by
    have hen := hsub en (by simp)
    have hen' := hsub en' (by simp)
    simp only [blockCk, stepR, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩, hrest⟩ := h
    refine ⟨⟨en'.ind.opposite, ?_, hout en hen en' (actual_all en' hen') hne hlab, fun e he => ?_⟩,
        ?_⟩
    · simp only [List.map_cons, List.cons_append, mvS]
      rw [nbr_P, mv_add, hmv]
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_iff_mem] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; simp only [mvS]; rw [nbr_P, mv_add, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        simp only [mvS]
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h6)
    · have := block_good S M Bl nx s hout hblank hnx en.c (en' :: rest)
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest
      simpa [mvS] using this

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

/-- The five original blocks retain their checked cells and blockers. Only
the unused producer premise on the terminal LU has been removed. -/
theorem good_routeM_proof (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (hout : ∀ en ∈ actualE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ actualE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (n : ℕ) (hn : 1 ≤ n) :
    GoodRoute S (BR n) (P ((31, 1, 0) + sh32 ((n : ℤ) - 1))) (routeM M n) := by
  obtain ⟨hT, hLt, hLf, hWc, hWl, hH⟩ := block_facts
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  have aT : ∀ x ∈ eT, x ∈ actualE := by
    intro x hx; simp only [actualE, List.mem_append]; tauto
  have aLt : ∀ x ∈ eLo true, x ∈ actualE := by
    intro x hx; simp only [actualE, List.mem_append]; tauto
  have aLf : ∀ x ∈ eLo false, x ∈ actualE := by
    intro x hx; simp only [actualE, List.mem_append]; tauto
  have aW : ∀ x ∈ eW, x ∈ actualE := by
    intro x hx; simp only [actualE, List.mem_append]; tauto
  have aH : ∀ x ∈ eH, x ∈ actualE := by
    intro x hx; simp only [actualE, List.mem_append]; tauto
  obtain ⟨eTl, eLt, eLf, eWl, nW, nH, nLt, nLf⟩ := ends_facts
  have bg := fun Bl nx s (hnx : ∃ n ∈ allE, n.t = EntR.t nx ∧ n.ind = EntR.ind nx) =>
    block_good S M Bl nx s hout hblank hnx
  have hseg := good_segG S M eLo eW eH luE n
    (fun f s => GoodRoute.mono (blk_sub (by simp)) _ _
      (bg [] (headE eW) s ⟨_, headE_mem sW, rfl, rfl⟩ (31, 8, 5) (eLo f)
        (by cases f <;> assumption) (by cases f <;> assumption)))
    (fun m hm1 hmn => by
      have h := bg [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (sh32 (m : ℤ))
        ⟨_, headE_mem sLf, rfl, rfl⟩ (30, 8, 5) eW aW hWc
      rw [mvS_shE] at h
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      rw [guide_shift m hm1]
      exact mem_BR (List.mem_append_left _ (List.mem_map.mpr
          ⟨m - 1, List.mem_range.mpr (by omega), rfl⟩)))
    (GoodRoute.mono (blk_sub (by
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      rw [sh32_zero, add_zero]
      exact mem_BR (by simp [blockersR]))) _ _
      (bg [(-1, 8, 4)] (headE eH) (sh32 0) ⟨_, headE_mem sH, rfl, rfl⟩ (30, 8, 5) eW aW hWl))
    (GoodRoute.mono (blk_sub (by simp)) _ _
      (bg [] luE (sh32 0) ⟨_, luE_mem, rfl, rfl⟩ (-1, 8, 5) eH aH hH))
    (fun f => by cases f <;> assumption) eWl nW nH (fun f => by cases f <;> assumption)
    n le_rfl
  have hTg := GoodRoute.mono (blk_sub (B := BR n) (by
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    rw [guide_shift' n hn]
    exact mem_BR (List.mem_append_left _ (List.mem_map.mpr
        ⟨n - 1, List.mem_range.mpr (by omega), rfl⟩)))) _ _
    (bg [(31, 8, 6)] (headE (eLo true)) (sh32 ((n : ℤ) - 1)) ⟨_, headE_mem sLt, rfl, rfl⟩
      (31, 1, 0) eT aT hT)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hd : decide (n' + 1 = n' + 1) = true := by simp
  have hs : sh32 (((n' + 1 : ℕ) : ℤ) - 1) = sh32 (n' : ℤ) := by push_cast; ring_nf
  rw [routeM, segG_succ, hd, List.map_append, List.append_assoc, List.append_assoc,
    map_cons_head _ (eLo true) nLt]
  rw [hs] at hTg ⊢
  refine glue eT _ _ _ _ (31, 8, 5) eTl hTg ?_
  intro en _ hc
  have := hseg
  rw [segG_succ, hd, List.map_append, List.append_assoc, List.append_assoc,
    map_cons_head _ (eLo true) nLt] at this
  rw [show (mvS M (sh32 (n' : ℤ)) en).1 = P ((31, 8, 5) + sh32 (n' : ℤ)) by simp [mvS, hc]]
  rw [show (((n' + 1 : ℕ) : ℤ) - 1) = (n' : ℤ) by push_cast; ring] at this
  simpa only [headM, List.append_assoc] using this

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.LftCopyReceiver in
open Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Passes.Lift.PaintLiftStock (copyRef) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Family.FOrientCore (OrientedBy) in
open Tile.Construction.Travel.TrvStationOrient (rot) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord in
open Tile.Construction.Passes.Lift.LftCopyGrammar in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Family.FOrientCore (OrientedBy) in
open Tile.Construction.Travel.TrvStationOrient (rot) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamGroupA in
open Tile.Construction.Family.OwnedFamGroupB in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.OwnedFamCbp in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Prefix.DropSource in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Travel.TrvStationOrient (rot) in
open Tile.Construction.Family.OwnedCore in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Travel.TrvStationOrient (rot) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Passes.Lift.Lift1RouteJ in
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P blk GoodRoute) in
open Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership (actualE) in
theorem solution :
    ∀ {L' : Type} [DecidableEq L'] (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (hout : ∀ en ∈ actualE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ actualE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (n : ℕ) (hn : 1 ≤ n),
    GoodRoute S (BR n) (P ((31, 1, 0) + sh32 ((n : ℤ) - 1))) (routeM M n) :=
  @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry.good_routeM_proof
end
