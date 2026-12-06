-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.StationRoute.throughLo_route
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:34:38.962025+00:00
-- url     : https://prove2.me/submissions/abc4f1b7-e286-49aa-ac97-1340cdefed9b

import Definitions.hex_9a.hex_fd.Def_Tile_Construction_Passes_Lift_PaintLiftGeom_grp
import Theorems.hex_c5.hex_c7.Thm_Tile_Construction_Passes_Delay_StationRoute_throughTerminal_route
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Init.Core
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Prelude

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

end KernelSnapshot

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Passes.Delay.IndexedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.IndexedRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

theorem rangeOccupied_succ {d : Nat} {Label : Type*}
    (B : Finset (Position d)) (move : Nat → PhysicalMove d Label) (k : Nat) :
    rangeOccupied B move (k+1) = insert (move k).1 (rangeOccupied B move k) := by
  ext q
  simp [rangeOccupied,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro (hB | ⟨j,hj,rfl⟩)
    · exact Or.inr (Or.inl hB)
    · by_cases he : j = k
      · subst j; exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨j,by omega,rfl⟩)
  · rintro (he | hB | ⟨j,hj,rfl⟩)
    · exact Or.inr ⟨k,by omega,he.symm⟩
    · exact Or.inl hB
    · exact Or.inr ⟨j,by omega,rfl⟩

theorem mem_occupiedAfter {d : Nat} {Label : Type*}
    (A : Finset (Position d)) (xs : List (PhysicalMove d Label)) (q : Position d) :
    q ∈ occupiedAfter A xs ↔ q ∈ A ∨ q ∈ xs.map Prod.fst := by
  induction xs generalizing A with
  | nil => simp [occupiedAfter]
  | cons x xs ih =>
    simpa [occupiedAfter,ih,Finset.mem_insert,or_assoc,or_left_comm,or_comm]
      using ih (insert x.1 A)

/-- Consecutive local steps assemble a route at its accumulated prefix cut.
The occupied-set successor law states exactly which current cell is inserted;
no parity, fixed terminal length, or receiver identity enters the induction. -/
theorem indexed_range_route {d : Nat} {Label : Type*} [DecidableEq Label]
    (S : System d Label) (index : PortIndex d Label)
    (move : Nat → PhysicalMove d Label)
    (occupied : Nat → Finset (Position d)) (count : Nat)
    (hsucc : ∀ k, occupied (k+1) = insert (move k).1 (occupied k))
    (hstep : ∀ k, k+1 < count →
      ∃ out, LocalStepOK S index (occupied k) ⟨move k,out,move (k+1)⟩)
    (n k : Nat) (hbound : k+n ≤ count) :
    RouteOK S index (occupied k) ((List.range' k n).map move) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range',RouteOK]
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S index (occupied k)
        ⟨move k,out,move (k+1)⟩) ∧ _
      constructor
      · exact hstep k (by omega)
      · have h := ih (k+1) (by omega)
        simpa only [hsucc,List.range'_succ,List.map_cons] using h

end Tile.Construction.Passes.Delay.IndexedRoute



end

-- source: Tile.Checker.RouteTransport
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The canonical index passes the inventory check of its own stock. -/
theorem canonicalIndex_checkB (T : Finset (PhysicalTile d Label)) :
    (canonicalIndex T).checkB T = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨k, t⟩
  simp only [PortIndex.proposedEntries, canonicalIndex, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, t', ⟨⟨k'', t''⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, ⟨(k, t), hmem, rfl⟩, t, ⟨(k, t), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩

variable {Label' : Type*} [DecidableEq Label']

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Passes.Delay.RouteFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Core

end Tile.Construction.Passes.Delay.StructuralRouteEntry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) (hin : incoming ≠ g)
    (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [hd, ↓reduceIte] at hface
        exact hedge _ (Option.some.inj hface)
      · simp only [hd, ↓reduceIte] at hface
        contradiction
    · simp only [hn, dite_false] at hface
      cases hf : finalPort with
      | none => simp only [hf] at hface; contradiction
      | some dl =>
        obtain ⟨d,l⟩ := dl
        simp only [hf] at hface
        by_cases hd : e = d
        · simp only [hd, ↓reduceIte] at hface
          exact hfinal d l hf hd (Option.some.inj hface)
        · simp only [hd, ↓reduceIte] at hface
          contradiction

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Delay.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Driver

/-- Project the source store path before checking any coordinate relation. -/
theorem rawStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (rawStorePiece μ p s b).map Prod.fst =
      rawStorePositions p b (delta s b).1 := by
  cases p <;>
    simp only [rawStorePiece, rawStorePositions, evenTerminal, oddTerminal,
      List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, Prod.fst] <;>
    rfl

theorem mapStoreInsertion (y x : Int)
    (xs : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label))
    (change : Position 3 → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label →
      PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hbridge : bridge.1 = pos x y 2) :
    (xs.flatMap fun (q,t) =>
      let translated := (northShift y q, change q t)
      if q = pos x y 2 then [bridge,translated] else [translated]).map Prod.fst =
    (xs.map Prod.fst).flatMap (fun q =>
      if q = pos x y 2 then [pos x y 2,northShift y q]
      else [northShift y q]) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rcases a with ⟨q,t⟩
      by_cases hq : q = pos x y 2
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, hbridge, ih]
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, ih]

theorem nativeStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeStorePiece μ p s b).map Prod.fst =
      nativeStorePositions p b (delta s b).1 := by
  simpa only [nativeStorePiece, nativeStorePositions,
    rawStore_positions, storeBridge] using
    mapStoreInsertion (sourceStoreY (delta s b).1) (storeX p)
      (rawStorePiece μ p s b) (changedStoreTile μ p s b)
      (storeBridge μ p s b) rfl

theorem nativeStorePositions_nodup (p : Parity) (b w : Bool) :
    (nativeStorePositions p b w).Nodup := by
  cases p <;> cases b <;> cases w <;>
    decide

theorem mapReturnInsertion {α : Type}
    (xs : List α) (point : α → Position 3)
    (tile : α → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    (xs.flatMap fun i =>
      let translated := (point i, tile i)
      if cross i then [translated, bridge] else [translated]).map Prod.fst =
    xs.flatMap (fun i => if cross i then [point i, bridge.1] else [point i]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases hc : cross i <;>
        simp [List.flatMap_cons, hc, List.map_append, ih]

theorem nativeReturn_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeReturnPiece μ p s b).map Prod.fst =
      nativeReturnPositions p (delta s b).1 := by
  simp only [nativeReturnPiece, List.map_append]
  rw [show (nativeReturnPath μ p s b).map Prod.fst =
      returnPathPositions p (delta s b).1 by
    simpa only [nativeReturnPath, returnPathPositions, returnBridge] using
      mapReturnInsertion
        (List.finRange (returnPoints p (delta s b).1).length)
        (fun i => let q := returnPoint p (delta s b).1 i;
          northShift (sourceStoreY (delta s b).1) (pos q.1 q.2.1 q.2.2))
        (changedReturnTile μ p s b)
        (crossesDown p (delta s b).1)
        (returnBridge μ p s b)]
  cases p <;>
    simp [nativeReturnPositions, oddLoTail, evenLoTail]

/-- Four parity/write coordinate cases, with no state or tile labels. -/
theorem nativeReturnPositions_nodup (p : Parity) (w : Bool) :
    (nativeReturnPositions p w).Nodup := by
  cases p <;> cases w <;>
    decide

theorem localMoves_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (localMoves μ p s b).map Prod.fst =
      stationPositions p b (delta s b).1 := by
  simp only [localMoves, stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, nativeReturn_positions]
  rfl

theorem readerCells_nodup (b : Bool) :
    (readerPositions b).Nodup := by
  cases b <;> decide

theorem guideCells_nodup : guidePositions.Nodup := by
  decide

theorem guideForkPositions_nodup :
    (guidePositions ++ [pos 31 1 0]).Nodup := by
  apply List.Nodup.append guideCells_nodup (by simp)
  apply List.disjoint_left.mpr
  intro q hq hsingle
  simp only [List.mem_singleton] at hsingle
  subst q
  exact (by decide : pos 31 1 0 ∉ guidePositions) hq

theorem readerStore_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (readerPositions b) (nativeStorePositions p b w) := by
  have hall : (readerPositions b).all (fun q =>
      decide (q ∉ nativeStorePositions p b w)) = true := by
    cases p <;> cases b <;> cases w <;> decide
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ nativeStorePositions p b w := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp hall q hq
  exact hnot hq'

theorem disjoint_of_all {xs ys : List (Position 3)}
    (h : xs.all (fun q => decide (q ∉ ys)) = true) :
    List.Disjoint xs ys := by
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ ys := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq
  exact hnot hq'

theorem readerReturn_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (readerPositions b) (nativeReturnPositions p w) := by
  apply disjoint_of_all
  cases p <;> cases b <;> cases w <;> decide

theorem readerGuideFork_disjoint (b : Bool) :
    List.Disjoint (readerPositions b) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  cases b <;> decide

theorem storeReturn_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (nativeStorePositions p b w) (nativeReturnPositions p w) := by
  apply disjoint_of_all
  cases p <;> cases b <;> cases w <;> decide

theorem storePositions_x_upper (p : Parity) (b w : Bool) :
    ∀ q ∈ nativeStorePositions p b w, q 0 ≤ 2 := by
  have h : (nativeStorePositions p b w).all (fun q => decide (q 0 ≤ 2)) = true := by
    cases p <;> cases b <;> cases w <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem returnPositions_x_upper (p : Parity) (w : Bool) :
    ∀ q ∈ nativeReturnPositions p w, q 0 ≤ 7 := by
  have h : (nativeReturnPositions p w).all (fun q => decide (q 0 ≤ 7)) = true := by
    cases p <;> cases w <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem guideFork_x_lower :
    ∀ q ∈ guidePositions ++ [pos 31 1 0], 8 ≤ q 0 := by
  have h : (guidePositions ++ [pos 31 1 0]).all (fun q => decide (8 ≤ q 0)) = true := by
    decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem storeGuideFork_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (nativeStorePositions p b w) (guidePositions ++ [pos 31 1 0]) := by
  apply List.disjoint_left.mpr
  intro q hstore hguide
  have hlow := guideFork_x_lower q hguide
  have hhigh := storePositions_x_upper p b w q hstore
  omega

theorem returnGuideFork_disjoint (p : Parity) (w : Bool) :
    List.Disjoint (nativeReturnPositions p w) (guidePositions ++ [pos 31 1 0]) := by
  apply List.disjoint_left.mpr
  intro q hreturn hguide
  have hlow := guideFork_x_lower q hguide
  have hhigh := returnPositions_x_upper p w q hreturn
  omega

theorem stationPositions_nodup (p : Parity) (b w : Bool) :
    (stationPositions p b w).Nodup := by
  simp only [stationPositions, List.append_assoc]
  apply List.Nodup.append (readerCells_nodup b)
  · apply List.Nodup.append (nativeStorePositions_nodup p b w)
    · apply List.Nodup.append (nativeReturnPositions_nodup p w)
        guideForkPositions_nodup (returnGuideFork_disjoint p w)
    · apply List.disjoint_left.mpr
      intro q hstore htail
      rcases List.mem_append.mp htail with hreturn | hguide
      · exact (List.disjoint_left.mp (storeReturn_disjoint p b w)) hstore hreturn
      · exact (List.disjoint_left.mp (storeGuideFork_disjoint p b w)) hstore hguide
  · apply List.disjoint_left.mpr
    intro q hreader htail
    rcases List.mem_append.mp htail with hstore | htail
    · exact (List.disjoint_left.mp (readerStore_disjoint p b w)) hreader hstore
    rcases List.mem_append.mp htail with hreturn | hguide
    · exact (List.disjoint_left.mp (readerReturn_disjoint p b w)) hreader hreturn
    · exact (List.disjoint_left.mp (readerGuideFork_disjoint b)) hreader hguide

/-- The complete station's actual source positions satisfy the driver Nodup
premise without evaluating any tile stock or control-state table. -/
theorem localMoves_positions_nodup
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((localMoves μ p s b).map Prod.fst).Nodup := by
  rw [localMoves_positions]
  exact stationPositions_nodup p b (delta s b).1

end Tile.Construction.Passes.Delay.Positions



end

-- source: Tile.Construction.Passes.Delay.StoreRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

theorem runY_lt (b w : Bool)
    (i : Fin (northRunCount b w)) :
    sourceStartY b + 1 + (i.val : Int) < sourceStoreY w := by
  have hi := i.isLt
  cases b <;> cases w <;>
    simp [northRunCount, sourceStartY, sourceStoreY] at hi ⊢ <;> omega

theorem runRaw_ne_terminal (p : Parity) (b w : Bool)
    (i : Fin (northRunCount b w)) :
    pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2 ≠
      pos (storeX p) (sourceStoreY w) 2 := by
  intro h
  have hy := congrArg (fun q : Position 3 => q 1) h
  have hlt := runY_lt b w i
  simp [pos] at hy
  omega

end Tile.Construction.Passes.Delay.StoreRun



end

-- source: Tile.Construction.Passes.Delay.PassRouteRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PassRouteRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.StoreRunRoute

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.StoreNorth

open Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.PassRouteNorth

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Inventory

theorem expand_start (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (startMoves μ p s b).flatMap (expandMove μ p s b) =
      startMoves μ p s b := by
  cases hw : (delta s b).1 <;> cases p <;> cases b <;>
    simp [startMoves,expandMove,patchMove,northShift,changedStoreTile,
      storeX,sourceStartY,sourceStoreY,pos,hw]

theorem expand_run (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    expandMove μ p s b
      (pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2,
        northRunTile μ p s b i) = [runMove μ p s b i] := by
  have hb := runRaw_ne_terminal p b (delta s b).1 i
  simp [expandMove,patchMove,runMove,hb]

theorem expand_terminal (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b).flatMap
      (expandMove μ p s b) =
        storeBridge μ p s b :: terminalMoves μ p s b := by
  cases p <;>
    simp [terminalMoves,evenTerminal,oddTerminal,expandMove,
      storeX,pos]

theorem nativeStore_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    nativeStorePiece μ p s b = startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b := by
  change ((startMoves μ p s b ++
      (List.finRange (northRunCount b (delta s b).1)).map
        (fun i => (pos (storeX p)
            (sourceStartY b + 1 + (i.val : Int)) 2,
          northRunTile μ p s b i))) ++
      (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b)).flatMap
      (expandMove μ p s b) = _
  rw [List.flatMap_append,List.flatMap_append,expand_start,expand_terminal]
  congr 1
  apply congrArg (List.append (startMoves μ p s b))
  simp only [List.flatMap_map]
  simp_rw [expand_run]
  generalize (List.finRange (northRunCount b (delta s b).1)) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,ih]

/-- Exact source-order expansion of the typed driver's actual template.
The store run and inserted bridge are the same moves checked by RouteOK. -/
theorem driver_template_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Driver.driver μ p).template s b =
      readerPiece μ p s b ++ startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b ++
      nativeReturnPiece μ p s b ++
      guidePiece μ p (delta s b).2 ++
      [(pos 31 1 0,forkTile μ p s b)] := by
  simp only [Tile.Construction.Passes.Delay.Driver.driver,
      Tile.Construction.Passes.Delay.Driver.localMoves,
    stationPiece,nativeStationPiece,nativeStore_decomposition]
  simp only [List.append_assoc]

/-- The common reader/store prefix is exactly the source reader and start list. -/
theorem start_eq_cornerPrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    readerPiece μ p s b ++ startMoves μ p s b = readerCornerPrefix μ p s b := by
  cases p <;>
    simp [readerCornerPrefix,readerBridgePrefix,readerRisePrefix,startMoves,
      oddReaderStorePrefix,readerStoreRoute,readerPiece,storeX,List.append_assoc]

end Tile.Construction.Passes.Delay.PassRouteRun



end

-- source: Tile.Construction.Passes.Delay.ReturnIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

theorem nativeReturnPath_eq_chunks (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    nativeReturnPath μ p s b =
      (List.finRange (returnPoints p (delta s b).1).length).flatMap
        (returnChunk μ p s b) := by
  rfl

/-- Consecutive source return points meet on opposite physical faces. This
checks only the fixed return polylines for the two parities and written bits;
it does not enumerate stock tiles or driver states. -/
theorem return_adjacent_opposite (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hi : i.val + 1 < (returnPoints p w).length) :
    (Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i)
      (returnPoint p w ⟨i.val + 1, hi⟩)).opposite =
      Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p w ⟨i.val + 1, hi⟩)
        (returnPoint p w i) := by
  cases p <;> cases w <;> decide +revert

theorem return_next_predecessor (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hi : i.val + 1 < (returnPoints p w).length) :
    predecessor p w ⟨i.val + 1, hi⟩ = returnPoint p w i := by
  simp [predecessor, returnPoint]

/-- At the source's downward bridge crossing, the incoming return edge is
not itself the downward face being rewritten. This bounded check concerns
only the two fixed return polylines, not a tile inventory. -/
theorem return_crossing_input_ne_ym (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i) (predecessor p w i) ≠ ym := by
  cases p <;> cases w <;> decide +revert

/-- The fixed return polyline enters the north17 bridge only once. This is a
geometry fact about its two source parameter bits, not a stock certificate. -/
theorem return_crossesIn_unique (p : Parity) (w : Bool)
    (i j : Fin (returnPoints p w).length)
    (hi : crossesIn p w i = true)
    (hj : crossesIn p w j = true) : i = j := by
  cases p <;> cases w <;> decide +revert

theorem firstReturn_position (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (firstReturn μ p s b).1 = pos 3 (sourceStoreY (delta s b).1 + 1) 0 := by
  cases p <;> cases hw : (delta s b).1 <;>
    simp [firstReturn,returnMove,returnPoint,returnPoints,oddReturnPoints,
      evenReturnPoints,northShift,pos,hw]

end Tile.Construction.Passes.Delay.ReturnIndexed



end

-- source: Tile.Construction.Passes.Delay.ReturnReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.PassRouteRun

theorem returnPathLabel_false {l g : Label}
    (he : some l = some g) (hl : isReturnPathWire l = false)
    (hg : isReturnPathWire g = true) : False := by
  have h := congrArg isReturnPathWire (Option.some.inj he)
  simp [hl,hg] at h

theorem noReturnPath_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Label)
    (h₁ : isReturnPathWire g₁ = false)
    (h₂ : isReturnPathWire g₂ = false) :
    NoReturnPath (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noReturnPath_readerTile (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (r : Role) :
    NoReturnPath (readerTile μ p s b r) := by
  intro e g hg he
  cases r <;> simp only [readerTile] at he <;>
    split_ifs at he <;> first
      | exact returnPathLabel_false he rfl hg
      | contradiction

theorem noReturnPath_guideTile (μ : Mode) (p : Parity)
    (s : DState) (i : Fin 63) :
    NoReturnPath (guideTile μ p s i) := by
  intro e g hg he
  simp only [guideTile] at he
  split_ifs at he <;> first
    | exact returnPathLabel_false he rfl hg
    | contradiction

theorem noReturnPath_forkTile (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    NoReturnPath (forkTile μ p s b) := by
  intro e g hg he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact returnPathLabel_false he rfl hg
    | contradiction

theorem noReturnPath_changedLoTile (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : NoReturnPath t) :
    NoReturnPath (changedLoTile μ p s b q t) := by
  intro e g hg he
  simp only [changedLoTile] at he
  split_ifs at he <;> try { exact returnPathLabel_false he rfl hg } <;>
    try contradiction
  exact ht e g hg he

theorem noReturnPath_evenLoTail (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoReturnPath x.2 := by
  intro x hx
  simp only [evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noReturnPath_tile2 <;> simp [isReturnPathWire]

theorem noReturnPath_oddLoTail (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoReturnPath x.2 := by
  intro x hx
  simp only [oddLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  apply noReturnPath_tile2 <;> simp [isReturnPathWire]

theorem noReturnPath_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k) :
    NoReturnPath (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isReturnPathWire l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i =>
    apply serialTile_ne_face
    · exact exclude _ rfl
    · intro n; apply exclude; cases k <;> rfl
    · intro d l hf hd
      cases k with
      | idle phase => simp [prefixFinal] at hf; obtain ⟨rfl, rfl⟩ := hf; exact exclude _ rfl
      | deposit phase bit first final =>
        cases final <;> simp [prefixFinal] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;> exact exclude _ rfl
      | dormant => simp [prefixFinal] at hf
  | tailFork h =>
    intro he
    simp only [roleTile,tailForkTile] at he
    split_ifs at he <;> first
      | exact returnPathLabel_false he rfl hg
      | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile,middleForkTile] at he
    split_ifs at he <;> first
      | exact returnPathLabel_false he rfl hg
      | contradiction
  | lowerFirst h i =>
    exact serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
      (some (xm,.west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | lowerMiddle h i =>
    exact serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
      (some (xm,.west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | west h i =>
    intro he
    simp only [roleTile,Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at he
    cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw,Option.map_some] at he
      exact returnPathLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp,nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

/-- Every physical receiver for a return-path or its second bridge wire is a
source store terminal or a native return-path tile. The terminal's outgoing
face is retained here; the queried direction distinguishes it later. -/
theorem returnPath_wire_source (t : PhysicalTile 3 Label)
    (ht : t ∈ delayFamily.stock) (e : Direction 3)
    (g : Label) (hg : isReturnPathWire g = true)
    (hf : t e = some g) :
    ∃ (μ : Mode) (p : Parity) (s : DState) (b : Bool)
      (q : Position 3),
      (q,t) ∈ nativeStorePiece μ p s b ∨
        (q,t) ∈ nativeReturnPath μ p s b := by
  rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨μ,p,s,b,q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
    simp only [stationPiece,nativeStationPiece,List.mem_append,
      List.mem_singleton] at hq
    rcases hq with (((hreader | hstore) | hreturn) | hguide) | hfork
    · obtain ⟨r,_,htile⟩ := List.mem_map.mp hreader
      have he : readerTile μ p s b r = t := congrArg Prod.snd htile
      rw [←he] at hf
      exact False.elim (noReturnPath_readerTile μ p s b r e g hg hf)
    · exact ⟨μ,p,s,b,q,Or.inl hstore⟩
    · simp only [nativeReturnPiece,List.mem_append] at hreturn
      rcases hreturn with hpath | htail
      · exact ⟨μ,p,s,b,q,Or.inr hpath⟩
      · obtain ⟨⟨q₀,t₀⟩,hraw,heq⟩ := List.mem_map.mp htail
        have ht₀ : NoReturnPath t₀ := by
          cases p
          · exact noReturnPath_evenLoTail μ .even s b (q₀,t₀) (by simpa using hraw)
          · exact noReturnPath_oddLoTail μ .odd s b (q₀,t₀) (by simpa using hraw)
        have he : t = changedLoTile μ p s b q₀ t₀ :=
          congrArg Prod.snd heq.symm
        rw [he] at hf
        exact False.elim
          (noReturnPath_changedLoTile μ p s b q₀ t₀ ht₀ e g hg hf)
    · obtain ⟨i,_,htile⟩ := List.mem_map.mp hguide
      have he : guideTile μ p (delta s b).2 i = t := congrArg Prod.snd htile
      rw [←he] at hf
      exact False.elim
        (noReturnPath_guideTile μ p (delta s b).2 i e g hg hf)
    · have he : t = forkTile μ p s b := congrArg Prod.snd hfork
      rw [he] at hf
      exact False.elim (noReturnPath_forkTile μ p s b e g hg hf)
  · obtain ⟨⟨⟨μ,p,s⟩,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    change roleTile μ p (keyOf s.val) r = t at he
    rw [←he] at hf
    exact False.elim
      (noReturnPath_roleTile μ p (keyOf s.val) r e g hg hf)

theorem rawStore_no_return0_xm (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (x : PhysicalMove 3 Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hf : x.2 xm = some (.north μ₀ (.returnPath tr₀ 0))) : False := by
  simp only [rawStorePiece,List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterminal
  · cases p
    · simp [storeX] at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals simp [startTile,bridgeStartTile,northCornerTile,
        tile2,xm,xp,ym,yp,zp,zm] at hf
    · simp [storeX] at hstart
      rcases hstart with (rfl | rfl) | rfl | rfl
      all_goals simp [startTile,startSecondTile,bridgeStartTile,
        northCornerTile,tile2,xm,xp,ym,yp,zp,zm] at hf
  · obtain ⟨i,_,he⟩ := List.mem_map.mp hrun
    subst x
    simp [northRunTile,tile2,xm,ym,yp,zp] at hf
  · cases p
    · change x ∈ evenTerminal μ .even s b at hterminal
      simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false]
        at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2,xm,xp,yp,ym,zp,zm] at hf
    · change x ∈ oddTerminal μ .odd s b at hterminal
      simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false]
        at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2,xm,xp,yp,ym,zp,zm] at hf

theorem nativeStore_no_return0_xm (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b) :
    x.2 xm ≠ some (.north μ₀ (.returnPath tr₀ 0)) := by
  intro hf
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge,tile2,xm,ym,yp] at hf
    · have he : changedStoreTile μ p s b q t xm = t xm := by
        simp [changedStoreTile,xm,ym,yp]
      have hfx : changedStoreTile μ p s b q t xm =
          some (.north μ₀ (.returnPath tr₀ 0)) := by
        simpa [hbridge] using hf
      rw [he] at hfx
      exact rawStore_no_return0_xm μ μ₀ p s b tr₀ (q,t) hraw hfx
  · simp only [hbridge,↓reduceIte,List.mem_singleton] at hpart
    subst x
    have he : changedStoreTile μ p s b q t xm = t xm := by
      simp [changedStoreTile,xm,ym,yp]
    change changedStoreTile μ p s b q t xm = _ at hf
    rw [he] at hf
    exact rawStore_no_return0_xm μ μ₀ p s b tr₀ (q,t) hraw hf

theorem returnTile_return0_xm (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hf : changedReturnTile μ p s b i xm =
      some (.north μ₀ (.returnPath tr₀ 0))) :
    i.val = 0 ∧ μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  have hraw : returnTile μ p s b i xm =
      some (.north μ₀ (.returnPath tr₀ 0)) := by
    simpa [changedReturnTile,xm,ym,yp] using hf
  simp only [returnTile] at hraw
  split_ifs at hraw <;> simp_all <;> omega

theorem nativeReturn_receiver0_xm (μ μ₀ : Mode) (p p₀ : Parity)
    (s : DState) (b : Bool) (s₀ : DState) (b₀ : Bool)
    (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPath μ p s b)
    (hf : x.2 xm = some (.north μ₀
      (.returnPath (transitionOf p₀ s₀ b₀) 0))) :
    p = p₀ ∧ μ = μ₀ ∧ s = s₀ ∧ b = b₀ ∧
      x.2 = (firstReturn μ₀ p₀ s₀ b₀).2 := by
  rw [nativeReturnPath_eq_chunks] at hx
  obtain ⟨i,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [returnChunk,hcross,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · obtain ⟨hi,hm,htr⟩ := returnTile_return0_xm μ μ₀ p s b
        (transitionOf p₀ s₀ b₀) i hf
      have hp : p = p₀ := congrArg Transition.parity htr
      have hs : s = s₀ := congrArg Transition.current htr
      have hb : b = b₀ := congrArg Transition.readBit htr
      subst p; subst s; subst b; subst μ
      refine ⟨rfl,rfl,rfl,rfl,?_⟩
      have he : i = ⟨0, by
            cases p₀ <;> cases hw : (delta s₀ b₀).1 <;>
              simp [returnPoints,oddReturnPoints,evenReturnPoints,hw]⟩ := Fin.ext hi
      exact congrArg (fun j => (returnMove μ₀ p₀ s₀ b₀ j).2) he
    · simp [returnBridge,tile2,xm,yp,ym] at hf
  · simp only [returnChunk,hcross,↓reduceIte,List.mem_singleton]
      at hpart
    have hxmove : x = returnMove μ p s b i := by simpa [hcross] using hpart
    subst x
    obtain ⟨hi,hm,htr⟩ := returnTile_return0_xm μ μ₀ p s b
      (transitionOf p₀ s₀ b₀) i hf
    have hp : p = p₀ := congrArg Transition.parity htr
    have hs : s = s₀ := congrArg Transition.current htr
    have hb : b = b₀ := congrArg Transition.readBit htr
    subst p; subst s; subst b; subst μ
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    have he : i = ⟨0, by
          cases p₀ <;> cases hw : (delta s₀ b₀).1 <;>
            simp [returnPoints,oddReturnPoints,evenReturnPoints,hw]⟩ := Fin.ext hi
    exact congrArg (fun j => (returnMove μ₀ p₀ s₀ b₀ j).2) he

theorem firstReturn_mem (μ : Mode) (p₀ : Parity) (s : DState)
    (b : Bool) :
    firstReturn μ p₀ s b ∈ nativeReturnPath μ p₀ s b := by
  rw [nativeReturnPath_eq_chunks]
  let i : Fin (returnPoints p₀ (delta s b).1).length :=
    ⟨0, by cases p₀ <;> cases hw : (delta s b).1 <;>
      simp [returnPoints,oddReturnPoints,evenReturnPoints,hw]⟩
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,?_⟩
  change firstReturn μ p₀ s b ∈ returnChunk μ p₀ s b i
  by_cases hc : crossesDown p₀ (delta s b).1 i = true <;>
    simp [returnChunk,hc,firstReturn,i]

theorem delayFamily_returnPath0_xm_fibre_parity (μ : Mode) (p₀ : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre xm
      (some (.north μ (.returnPath (transitionOf p₀ s b) 0))) =
        {(firstReturn μ p₀ s b).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ :=
      returnPath_wire_source t ht xm
        (.north μ (.returnPath (transitionOf p₀ s b) 0)) rfl hf
    rcases hq with hstore | hreturn
    · exact False.elim
        (nativeStore_no_return0_xm μ' μ p' s' b'
          (transitionOf p₀ s b) (q,t) hstore hf)
    · obtain ⟨hp,hm,hs,hb,he⟩ :=
        nativeReturn_receiver0_xm μ' μ p' p₀ s' b' s b (q,t) hreturn hf
      exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    have hpath := firstReturn_mem μ p₀ s b
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_),?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p₀,s,b,(firstReturn μ p₀ s b).1,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_left _ hpath)))
    · cases p₀ <;> cases hw : (delta s b).1 <;>
        simp [firstReturn,returnMove,returnPoint,returnPoints,
          oddReturnPoints,evenReturnPoints,changedReturnTile,returnTile,predecessor,
          sourceStoreY,hw,xm,ym,yp,
          Tile.Construction.Passes.Fan.StructuralGuide.toward]

theorem terminal_returnHead_localStep_parity (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : (penultimateTerminal μ p s b).1 ∈ occupied)
    (hvacant : (firstReturn μ p s b).1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨lastTerminal μ p s b,xp,
        firstReturn μ p s b⟩ := by
  refine ⟨?_,hvacant,?_,?_⟩
  · rw [firstReturn_position]
    have hq : (lastTerminal μ p s b).1 =
        pos 2 (sourceStoreY (delta s b).1 + 1) 0 := by
      cases p <;> simp [lastTerminal,penultimateTerminal,
        Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove,
            Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount,terminalMoves,evenTerminal,
            oddTerminal,
        patchMove,northShift,pos]
    change nbr (lastTerminal μ p s b).1 xp = _
    rw [hq]
    ext k
    fin_cases k <;>
      norm_num [nbr,pos,Position.translate,Direction.step,
        Pi.single_apply,AxisSign.coefficient,xp] <;> omega
  · have hface : (lastTerminal μ p s b).2 xp =
        some (.north μ (.returnPath (transitionOf p s b) 0)) := by
      cases p <;> simp [lastTerminal,penultimateTerminal,
        Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove,
            Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount,terminalMoves,evenTerminal,
            oddTerminal,
        patchMove,changedStoreTile,tile2,xp,zp,storeX,pos]
    have hop : xp.opposite = xm := by decide
    simp only [indexedIncoming,hface,hpositive,↓reduceIte,hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (xm,some (.north μ (.returnPath (transitionOf p s b) 0))) t]
    rw [hstock]
    rw [← Tile.Construction.Family.Family.mem_fibre,delayFamily_returnPath0_xm_fibre_parity]
  · intro d hne
    by_cases hzp : d = zp
    · left
      subst d
      have hgeom : nbr (lastTerminal μ p s b).1 zp =
          (penultimateTerminal μ p s b).1 := by
        have hq5 : (lastTerminal μ p s b).1 =
            pos 2 (sourceStoreY (delta s b).1 + 1) 0 := by
          cases p <;> simp [lastTerminal,penultimateTerminal,
        Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove,
            Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount,terminalMoves,evenTerminal,
            oddTerminal,
            patchMove,northShift,pos]
        have hq4 : (penultimateTerminal μ p s b).1 =
            pos 2 (sourceStoreY (delta s b).1 + 1) 1 := by
          cases p <;> simp [lastTerminal,penultimateTerminal,
        Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove,
            Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount,terminalMoves,evenTerminal,
            oddTerminal,
            patchMove,northShift,pos]
        rw [hq5,hq4]
        ext k
        fin_cases k <;>
          norm_num [nbr,pos,Position.translate,Direction.step,
            Pi.single_apply,AxisSign.coefficient,Fin.ext_iff,zp] <;> omega
      rw [hgeom]
      exact hprev
    · right
      have hxp : d ≠ xp := by simpa only using hne
      cases p <;> simp [indexedIncoming,lastTerminal,penultimateTerminal,
        Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove,
            Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount,terminalMoves,
        evenTerminal,oddTerminal,patchMove,changedStoreTile,tile2,hzp,hxp,
        storeX,pos]

theorem changedReturn_returnPath_source (μ ν : Mode)
    (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (e : Direction 3) (tr : Transition) (k : Nat)
    (hf : changedReturnTile μ p s b i e =
      some (.north ν (.returnPath tr k))) :
    returnTile μ p s b i e =
      some (.north ν (.returnPath tr k)) := by
  simp only [changedReturnTile] at hf
  split_ifs at hf <;> try { cases Option.some.inj hf }
  exact hf

theorem returnTile_receiver_index (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i j : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hf : changedReturnTile μ p s b j
      (Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (returnPoint p (delta s b).1 ⟨i.val+1,hi⟩)).opposite =
      some (.north μ (.returnPath (transitionOf p s b) (i.val+1)))) :
    j.val = i.val + 1 := by
  let d := Tile.Construction.Passes.Fan.StructuralGuide.toward
    (returnPoint p (delta s b).1 i)
    (returnPoint p (delta s b).1 ⟨i.val+1,hi⟩)
  have hraw := changedReturn_returnPath_source μ μ p s b j d.opposite
    (transitionOf p s b) (i.val+1) hf
  simp only [returnTile] at hraw
  by_cases hin : d.opposite = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p (delta s b).1 j) (predecessor p (delta s b).1 j)
  · rw [if_pos hin] at hraw
    have h := (NorthPort.returnPath.inj
      (Label.north.inj (Option.some.inj hraw)).2).2
    simpa using h
  · rw [if_neg hin] at hraw
    by_cases hout : d.opposite = Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 j) (successor p (delta s b).1 j)
    · rw [if_pos hout] at hraw
      by_cases hj : j.val + 1 < (returnPoints p (delta s b).1).length
      · rw [if_pos hj] at hraw
        have h := (NorthPort.returnPath.inj
          (Label.north.inj (Option.some.inj hraw)).2).2
        have heq : j = i := Fin.ext (by omega)
        subst j
        have hs : successor p (delta s b).1 i =
            returnPoint p (delta s b).1 ⟨i.val+1,hi⟩ := by
          simp [successor,hi]
        rw [hs] at hout
        exact False.elim (Direction.opposite_ne_self d hout)
      · rw [if_neg hj] at hraw
        simp at hraw
    · rw [if_neg hout] at hraw
      contradiction

theorem rawStore_no_returnSucc (μ ν : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr : Transition) (k : Nat)
    (x : PhysicalMove 3 Label) (hx : x ∈ rawStorePiece μ p s b)
    (e : Direction 3)
    (hf : x.2 e = some (.north ν (.returnPath tr (k+1)))) : False := by
  simp only [rawStorePiece,List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterminal
  · cases p
    · simp [storeX] at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals simp [startTile,bridgeStartTile,northCornerTile,
        tile2] at hf <;> split_ifs at hf <;> simp_all
    · simp [storeX] at hstart
      rcases hstart with (rfl | rfl) | rfl | rfl
      all_goals simp [startTile,startSecondTile,bridgeStartTile,
        northCornerTile,tile2] at hf <;> split_ifs at hf <;> simp_all
  · obtain ⟨i,_,he⟩ := List.mem_map.mp hrun
    subst x
    simp [northRunTile,tile2] at hf
    split_ifs at hf <;> simp_all
  · cases p
    · change x ∈ evenTerminal μ .even s b at hterminal
      simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false]
        at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2] at hf <;> split_ifs at hf <;>
        simp_all <;> omega
    · change x ∈ oddTerminal μ .odd s b at hterminal
      simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false]
        at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2] at hf <;> split_ifs at hf <;>
        simp_all <;> omega

theorem nativeStore_no_returnSucc (μ ν : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr : Transition) (k : Nat)
    (x : PhysicalMove 3 Label) (hx : x ∈ nativeStorePiece μ p s b)
    (e : Direction 3) :
    x.2 e ≠ some (.north ν (.returnPath tr (k+1))) := by
  intro hf
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge,tile2] at hf
      split_ifs at hf <;> simp_all
    · have hfx : changedStoreTile μ p s b q t e =
          some (.north ν (.returnPath tr (k+1))) := by
        simpa [hbridge] using hf
      simp only [changedStoreTile] at hfx
      split_ifs at hfx <;> try { simp at hfx }
      exact rawStore_no_returnSucc μ ν p s b tr k (q,t) hraw e hfx
  · simp only [hbridge,↓reduceIte,List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t e = _ at hf
    simp only [changedStoreTile] at hf
    split_ifs at hf <;> try { simp at hf }
    exact rawStore_no_returnSucc μ ν p s b tr k (q,t) hraw e hf

theorem rawStore_no_bridge1 (μ ν : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr : Transition) (out : Bool)
    (x : PhysicalMove 3 Label) (hx : x ∈ rawStorePiece μ p s b)
    (e : Direction 3)
    (hf : x.2 e = some (.north ν (.bridge tr 1 out))) : False := by
  simp only [rawStorePiece,List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterminal
  · cases p
    · simp [storeX] at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals simp [startTile,bridgeStartTile,northCornerTile,
        tile2] at hf <;> split_ifs at hf <;> simp_all
    · simp [storeX] at hstart
      rcases hstart with (rfl | rfl) | rfl | rfl
      all_goals simp [startTile,startSecondTile,bridgeStartTile,
        northCornerTile,tile2] at hf <;> split_ifs at hf <;> simp_all
  · obtain ⟨i,_,he⟩ := List.mem_map.mp hrun
    subst x
    simp [northRunTile,tile2] at hf
    split_ifs at hf <;> simp_all
  · cases p
    · change x ∈ evenTerminal μ .even s b at hterminal
      simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false]
        at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2] at hf <;> split_ifs at hf <;>
        simp_all <;> omega
    · change x ∈ oddTerminal μ .odd s b at hterminal
      simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false]
        at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2] at hf <;> split_ifs at hf <;>
        simp_all <;> omega

theorem nativeStore_no_bridge1 (μ ν : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr : Transition) (out : Bool)
    (x : PhysicalMove 3 Label) (hx : x ∈ nativeStorePiece μ p s b)
    (e : Direction 3) :
    x.2 e ≠ some (.north ν (.bridge tr 1 out)) := by
  intro hf
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge,tile2] at hf
      split_ifs at hf <;> simp_all
    · have hfx : changedStoreTile μ p s b q t e =
          some (.north ν (.bridge tr 1 out)) := by
        simpa [hbridge] using hf
      simp only [changedStoreTile] at hfx
      split_ifs at hfx <;> try { simp at hfx }
      exact rawStore_no_bridge1 μ ν p s b tr out (q,t) hraw e hfx
  · simp only [hbridge,↓reduceIte,List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t e = _ at hf
    simp only [changedStoreTile] at hf
    split_ifs at hf <;> try { simp at hf }
    exact rawStore_no_bridge1 μ ν p s b tr out (q,t) hraw e hf

theorem changedReturn_label_decode (μ ν : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (j : Fin (returnPoints p (delta s b).1).length)
    (e : Direction 3) (tr : Transition) (k : Nat)
    (hf : changedReturnTile μ p s b j e =
      some (.north ν (.returnPath tr k))) :
    μ = ν ∧ transitionOf p s b = tr := by
  have hraw := changedReturn_returnPath_source μ ν p s b j e tr k hf
  simp only [returnTile] at hraw
  split_ifs at hraw <;> simp_all

theorem nativeReturn_receiver_succ
    (μ ν : Mode) (p q : Parity)
    (s t : DState) (b c : Bool)
    (i : Fin (returnPoints q (delta t c).1).length)
    (hi : i.val + 1 < (returnPoints q (delta t c).1).length)
    (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPath μ p s b)
    (hf : x.2
      (Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint q (delta t c).1 i)
        (returnPoint q (delta t c).1 ⟨i.val+1,hi⟩)).opposite =
        some (.north ν (.returnPath (transitionOf q t c) (i.val+1)))) :
    μ = ν ∧ p = q ∧ s = t ∧ b = c ∧
      x.2 = (returnMove ν q t c ⟨i.val+1,hi⟩).2 := by
  rw [nativeReturnPath_eq_chunks] at hx
  obtain ⟨j,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 j = true
  · simp only [returnChunk,hcross,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · have hface : changedReturnTile μ p s b j
          (Tile.Construction.Passes.Fan.StructuralGuide.toward
            (returnPoint q (delta t c).1 i)
            (returnPoint q (delta t c).1 ⟨i.val+1,hi⟩)).opposite =
          some (.north ν (.returnPath (transitionOf q t c) (i.val+1))) := hf
      obtain ⟨hm,htr⟩ := changedReturn_label_decode μ ν p s b j _
        (transitionOf q t c) (i.val+1) hface
      have hp : p = q := congrArg Transition.parity htr
      have hs : s = t := congrArg Transition.current htr
      have hb : b = c := congrArg Transition.readBit htr
      subst p; subst s; subst b; subst μ
      have hj := returnTile_receiver_index ν q t c i j hi hface
      have he : j = ⟨i.val+1,hi⟩ := Fin.ext hj
      subst j
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    · simp [returnBridge,tile2] at hf
      split_ifs at hf <;> simp_all
  · have hxmove : x = returnMove μ p s b j := by
      simpa [returnChunk,hcross] using hpart
    subst x
    obtain ⟨hm,htr⟩ := changedReturn_label_decode μ ν p s b j _
      (transitionOf q t c) (i.val+1) hf
    have hp : p = q := congrArg Transition.parity htr
    have hs : s = t := congrArg Transition.current htr
    have hb : b = c := congrArg Transition.readBit htr
    subst p; subst s; subst b; subst μ
    have hj := returnTile_receiver_index ν q t c i j hi hf
    have he : j = ⟨i.val+1,hi⟩ := Fin.ext hj
    subst j
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem returnMove_mem_nativeReturnPath (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length) :
    returnMove μ p s b i ∈ nativeReturnPath μ p s b := by
  rw [nativeReturnPath_eq_chunks]
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_finRange i, ?_⟩
  by_cases hc : crossesDown p (delta s b).1 i = true <;>
    simp [returnChunk, hc]

/-- On an ordinary source return edge, the next physical tile receives the
actual indexed wire. The bridge crossing is handled as a separate route role. -/
theorem returnMove_succ_face (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hin : crossesIn p (delta s b).1 ⟨i.val + 1, hi⟩ = false) :
    (returnMove μ p s b ⟨i.val + 1, hi⟩).2
      (Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (returnPoint p (delta s b).1 ⟨i.val + 1, hi⟩)).opposite =
      some (.north μ (.returnPath (transitionOf p s b) (i.val + 1))) := by
  let j : Fin (returnPoints p (delta s b).1).length := ⟨i.val + 1, hi⟩
  have hdir :
      (Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (returnPoint p (delta s b).1 j)).opposite =
      Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 j)
        (predecessor p (delta s b).1 j) := by
    rw [return_adjacent_opposite p (delta s b).1 i hi]
    rw [return_next_predecessor p (delta s b).1 i hi]
  rw [hdir]
  change changedReturnTile μ p s b j
    (Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p (delta s b).1 j)
      (predecessor p (delta s b).1 j)) = _
  have hinj : crossesIn p (delta s b).1 j = false := hin
  have hnotDown : ¬(crossesDown p (delta s b).1 j = true ∧
      Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 j)
        (predecessor p (delta s b).1 j) = ym) := by
    rintro ⟨hc,he⟩
    exact return_crossing_input_ne_ym p (delta s b).1 j hc he
  simp [changedReturnTile, returnTile, hinj, hnotDown]
  rfl

/-- The complete typed DELAY family has one receiver at a non-bridge source
return edge. This is a family fibre statement; it does not assert a full-U4
receiver law or a route with discharged vacancy premises. -/
theorem delayFamily_returnPath_succ_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hin : crossesIn p (delta s b).1 ⟨i.val + 1, hi⟩ = false) :
    delayFamily.fibre
      (Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (returnPoint p (delta s b).1 ⟨i.val + 1, hi⟩)).opposite
      (some (.north μ (.returnPath (transitionOf p s b) (i.val + 1)))) =
      {(returnMove μ p s b ⟨i.val + 1, hi⟩).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht, hf⟩
    obtain ⟨ν,q,u,c,x,hx⟩ := returnPath_wire_source t ht _ _ rfl hf
    rcases hx with hstore | hreturn
    · exact False.elim (nativeStore_no_returnSucc ν μ q u c
        (transitionOf p s b) i.val (x,t) hstore _ hf)
    · obtain ⟨_,_,_,_,he⟩ := nativeReturn_receiver_succ
        ν μ q p u s c b i hi (x,t) hreturn hf
      exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    have hpath := returnMove_mem_nativeReturnPath μ p s b ⟨i.val + 1, hi⟩
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,b,(returnMove μ p s b ⟨i.val + 1, hi⟩).1, ?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_left _ hpath)))
    · exact returnMove_succ_face μ p s b i hi hin

/-- On its incoming yp face, the inserted second bridge receives only the
outgoing wire of the source return tile at the unique downward crossing. -/
theorem nativeReturn_bridgeFalse_yp (μ ν : Mode) (p q : Parity)
    (s t : DState) (b c : Bool)
    (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPath μ p s b)
    (hf : x.2 yp = some (.north ν
      (.bridge (transitionOf q t c) 1 false))) :
    x.2 = (returnBridge ν q t c).2 := by
  rw [nativeReturnPath_eq_chunks] at hx
  obtain ⟨i,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hc : crossesDown p (delta s b).1 i = true
  · simp only [returnChunk,hc,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · have hdir : yp ≠ ym := by decide
      simp [returnMove,changedReturnTile,returnTile] at hf
      split_ifs at hf <;> simp_all
    · have he : (.north μ (.bridge (transitionOf p s b) 1 false) : Label) =
          .north ν (.bridge (transitionOf q t c) 1 false) := by
        simpa [returnBridge,tile2,yp,ym] using hf
      have hm : μ = ν := (Label.north.inj he).1
      have htr : transitionOf p s b = transitionOf q t c :=
        (NorthPort.bridge.inj (Label.north.inj he).2).1
      have hp : p = q := congrArg Transition.parity htr
      have hs : s = t := congrArg Transition.current htr
      have hb : b = c := congrArg Transition.readBit htr
      subst p; subst s; subst b; subst μ
      rfl
  · have hfalse : crossesDown p (delta s b).1 i = false := by
      cases hval : crossesDown p (delta s b).1 i <;> simp_all
    have hxmove : x = returnMove μ p s b i := by
      simpa [returnChunk,hfalse] using hpart
    subst x
    have hdir : yp ≠ ym := by decide
    simp [returnMove,changedReturnTile,returnTile] at hf
    split_ifs at hf <;> simp_all

end Tile.Construction.Passes.Delay.ReturnReceivers



end

-- source: Tile.Construction.Passes.Delay.ReturnBridge
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnBridge

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnReceivers

open Tile.Construction.Passes.Delay.Store

theorem changedReturn_bridgeTrue_decode (μ ν : Mode)
    (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (tr : Transition)
    (hf : changedReturnTile μ p s b i yp =
      some (.north ν (.bridge tr 1 true))) :
    crossesIn p (delta s b).1 i = true ∧
      μ = ν ∧ transitionOf p s b = tr := by
  by_cases hin : crossesIn p (delta s b).1 i = true
  · have he : (.north μ (.bridge (transitionOf p s b) 1 true) : Label) =
        .north ν (.bridge tr 1 true) := by
      simpa [changedReturnTile,hin,yp,ym] using hf
    exact ⟨hin,(Label.north.inj he).1,
      (NorthPort.bridge.inj (Label.north.inj he).2).1⟩
  · have hraw : returnTile μ p s b i yp =
        some (.north ν (.bridge tr 1 true)) := by
      simpa [changedReturnTile,hin,yp,ym] using hf
    simp [returnTile] at hraw
    split_ifs at hraw <;> simp_all

theorem nativeReturn_bridgeTrue_yp (μ ν : Mode) (p q : Parity)
    (s t : DState) (b c : Bool)
    (j : Fin (returnPoints q (delta t c).1).length)
    (hj : crossesIn q (delta t c).1 j = true)
    (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPath μ p s b)
    (hf : x.2 yp = some (.north ν
      (.bridge (transitionOf q t c) 1 true))) :
    x.2 = (returnMove ν q t c j).2 := by
  rw [nativeReturnPath_eq_chunks] at hx
  obtain ⟨i,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hc : crossesDown p (delta s b).1 i = true
  · simp only [returnChunk,hc,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · obtain ⟨hin,hm,htr⟩ := changedReturn_bridgeTrue_decode μ ν p s b i
        (transitionOf q t c) hf
      have hp : p = q := congrArg Transition.parity htr
      have hs : s = t := congrArg Transition.current htr
      have hb : b = c := congrArg Transition.readBit htr
      subst p; subst s; subst b; subst μ
      have he := return_crossesIn_unique q (delta t c).1 i j hin hj
      subst i
      rfl
    · simp [returnBridge,tile2,yp,ym] at hf
  · have hfalse : crossesDown p (delta s b).1 i = false := by
      cases hval : crossesDown p (delta s b).1 i <;> simp_all
    have hxmove : x = returnMove μ p s b i := by
      simpa [returnChunk,hfalse] using hpart
    subst x
    obtain ⟨hin,hm,htr⟩ := changedReturn_bridgeTrue_decode μ ν p s b i
      (transitionOf q t c) hf
    have hp : p = q := congrArg Transition.parity htr
    have hs : s = t := congrArg Transition.current htr
    have hb : b = c := congrArg Transition.readBit htr
    subst p; subst s; subst b; subst μ
    have he := return_crossesIn_unique q (delta t c).1 i j hin hj
    subst i
    rfl

theorem returnMove_mem_path (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length) :
    returnMove μ p s b i ∈ nativeReturnPath μ p s b := by
  rw [nativeReturnPath_eq_chunks]
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange i,?_⟩
  by_cases hc : crossesDown p (delta s b).1 i = true <;>
    simp [returnChunk,hc]

theorem returnBridge_mem_path (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : crossesDown p (delta s b).1 i = true) :
    returnBridge μ p s b ∈ nativeReturnPath μ p s b := by
  rw [nativeReturnPath_eq_chunks]
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange i,?_⟩
  simp [returnChunk,hi]

theorem delayFamily_bridgeFalse_yp_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : crossesDown p (delta s b).1 i = true) :
    delayFamily.fibre yp
      (some (.north μ (.bridge (transitionOf p s b) 1 false))) =
      {(returnBridge μ p s b).2} := by
  ext tile
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨ν,q,t,c,x,hx⟩ := returnPath_wire_source tile ht yp _
      (by simp [isReturnPathWire]) hface
    rcases hx with hstore | hreturn
    · exact False.elim (nativeStore_no_bridge1 ν μ q t c
        (transitionOf p s b) false (x,tile) hstore yp hface)
    · exact Finset.mem_singleton.mpr
        (nativeReturn_bridgeFalse_yp ν μ q p t s c b
          (x,tile) hreturn hface)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst tile
    have hpath := returnBridge_mem_path μ p s b i hi
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_),?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,b,(returnBridge μ p s b).1,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_left _ hpath)))
    · simp [returnBridge,tile2,yp,ym]

theorem delayFamily_bridgeTrue_yp_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (j : Fin (returnPoints p (delta s b).1).length)
    (hj : crossesIn p (delta s b).1 j = true) :
    delayFamily.fibre yp
      (some (.north μ (.bridge (transitionOf p s b) 1 true))) =
      {(returnMove μ p s b j).2} := by
  ext tile
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨ν,q,t,c,x,hx⟩ := returnPath_wire_source tile ht yp _
      (by simp [isReturnPathWire]) hface
    rcases hx with hstore | hreturn
    · exact False.elim (nativeStore_no_bridge1 ν μ q t c
        (transitionOf p s b) true (x,tile) hstore yp hface)
    · exact Finset.mem_singleton.mpr
        (nativeReturn_bridgeTrue_yp ν μ q p t s c b j hj
          (x,tile) hreturn hface)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst tile
    have hpath := returnMove_mem_path μ p s b j
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_),?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,b,(returnMove μ p s b j).1,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_left _ hpath)))
    · simp [returnMove,changedReturnTile,hj,yp,ym]

/-- The source return polyline enters the second north17 bridge on the very
next point after its unique downward crossing. -/
theorem crossing_next_is_in (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hi : i.val + 1 < (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    crossesIn p w ⟨i.val + 1, hi⟩ = true := by
  cases p <;> cases w <;> decide +revert

theorem crossing_next_iff (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hi : i.val + 1 < (returnPoints p w).length) :
    crossesDown p w i = crossesIn p w ⟨i.val + 1, hi⟩ := by
  cases p <;> cases w <;> decide +revert

theorem crossing_down_source_point (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    returnPoint p w i =
      (if p == .odd then 5 else 3, sourceStoreY w, 3) := by
  cases p <;> cases w <;> decide +revert

theorem crossing_down_output_dir (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i) (successor p w i) = ym := by
  cases p <;> cases w <;> decide +revert

theorem crossing_down_not_in (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    crossesIn p w i = false := by
  cases p <;> cases w <;> decide +revert

theorem crossing_in_input_dir (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hc : crossesIn p w i = true) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i) (predecessor p w i) = yp := by
  cases p <;> cases w <;> decide +revert

theorem return_no_reverse (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i) (predecessor p w i) ≠
    Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i) (successor p w i) := by
  cases p <;> cases w <;> decide +revert

theorem crossing_down_bridge_neighbor (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true) :
    nbr (returnMove μ p s b i).1 ym =
      (returnBridge μ p s b).1 := by
  have hq := crossing_down_source_point p (delta s b).1 i hc
  simp only [returnMove,returnBridge]
  rw [hq]
  ext k
  fin_cases k <;>
    simp [nbr,northShift,pos,Position.translate,Direction.step,
      Pi.single_apply,AxisSign.coefficient,ym] <;> omega

theorem crossing_down_output_face (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true) :
    (returnMove μ p s b i).2 ym =
      some (.north μ (.bridge (transitionOf p s b) 1 false)) := by
  simp [returnMove,changedReturnTile,hc]

theorem crossing_down_other_empty (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true)
    (d : Direction 3) (hdir : d ≠ ym)
    (hinput : d ≠ Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p (delta s b).1 i)
      (predecessor p (delta s b).1 i)) :
    (returnMove μ p s b i).2 d = none := by
  have hno := crossing_down_not_in p (delta s b).1 i hc
  have hout := crossing_down_output_dir p (delta s b).1 i hc
  simp [returnMove,changedReturnTile,returnTile,hdir,hinput,hout,hno]

/-- The source return tile enters the inserted second bridge. The explicit
cut contains its predecessor and leaves the bridge site vacant. -/
theorem crossing_down_bridge_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true)
    (occupied : Finset (Position 3))
    (hprev : nbr (returnMove μ p s b i).1
      (Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (predecessor p (delta s b).1 i)) ∈ occupied)
    (hvacant : (returnBridge μ p s b).1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨returnMove μ p s b i,ym,returnBridge μ p s b⟩ := by
  refine ⟨crossing_down_bridge_neighbor μ p s b i hc,hvacant,?_,?_⟩
  · have hface := crossing_down_output_face μ p s b i hc
    have hop : ym.opposite = yp := by decide
    simp only [indexedIncoming,hface,hpositive,↓reduceIte,hop]
    ext tile
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (yp,some (.north μ (.bridge (transitionOf p s b) 1 false))) tile]
    rw [hstock]
    rw [← Tile.Construction.Family.Family.mem_fibre,delayFamily_bridgeFalse_yp_fibre μ p s b i hc]
  · intro d hne
    by_cases hp : d = Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (predecessor p (delta s b).1 i)
    · left
      subst d
      exact hprev
    · right
      have hnone := crossing_down_other_empty μ p s b i hc d hne hp
      simp [indexedIncoming,hnone]

theorem crossing_next_source_point (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hi : i.val + 1 < (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    returnPoint p w ⟨i.val + 1, hi⟩ =
      (if p == .odd then 5 else 3, sourceStoreY w - 1, 3) := by
  cases p <;> cases w <;> decide +revert

theorem bridge_down_neighbor_next (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true) :
    nbr (returnBridge μ p s b).1 ym =
      (returnMove μ p s b ⟨i.val + 1, hi⟩).1 := by
  have hq := crossing_next_source_point p (delta s b).1 i hi hc
  simp only [returnMove,returnBridge]
  rw [hq]
  ext k
  fin_cases k <;>
    simp [nbr,northShift,pos,Position.translate,Direction.step,
      Pi.single_apply,AxisSign.coefficient,ym] <;> omega

theorem bridge_up_neighbor_previous (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true) :
    nbr (returnBridge μ p s b).1 yp =
      (returnMove μ p s b i).1 := by
  have hq := crossing_down_source_point p (delta s b).1 i hc
  simp only [returnMove,returnBridge]
  rw [hq]
  ext k
  fin_cases k <;>
    simp [nbr,northShift,pos,Position.translate,Direction.step,
      Pi.single_apply,AxisSign.coefficient,yp] <;> omega

/-- The inserted bridge emits its second wire to the next source return
tile. Its upward face is blocked by the preceding return placement. -/
theorem bridge_next_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true)
    (occupied : Finset (Position 3))
    (hprev : (returnMove μ p s b i).1 ∈ occupied)
    (hvacant : (returnMove μ p s b ⟨i.val + 1, hi⟩).1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨returnBridge μ p s b,ym,
        returnMove μ p s b ⟨i.val + 1, hi⟩⟩ := by
  refine ⟨bridge_down_neighbor_next μ p s b i hi hc,hvacant,?_,?_⟩
  · have hface : (returnBridge μ p s b).2 ym =
        some (.north μ (.bridge (transitionOf p s b) 1 true)) := by
      simp [returnBridge,tile2,ym,yp]
    have hop : ym.opposite = yp := by decide
    have hin := crossing_next_is_in p (delta s b).1 i hi hc
    simp only [indexedIncoming,hface,hpositive,↓reduceIte,hop]
    ext tile
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (yp,some (.north μ (.bridge (transitionOf p s b) 1 true))) tile]
    rw [hstock]
    rw [← Tile.Construction.Family.Family.mem_fibre,
      delayFamily_bridgeTrue_yp_fibre μ p s b ⟨i.val + 1, hi⟩ hin]
  · intro d hne
    by_cases hp : d = yp
    · left
      subst d
      rw [bridge_up_neighbor_previous μ p s b i hc]
      exact hprev
    · right
      simp [indexedIncoming,returnBridge,tile2,hne,hp]

end Tile.Construction.Passes.Delay.ReturnBridge



end

-- source: Tile.Construction.Passes.Delay.ReturnRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnReceivers

open Tile.Construction.Passes.Delay.ReturnBridge

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StoreCorner

theorem ordinary_output_face (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hn : crossesDown p (delta s b).1 i = false) :
    (returnMove μ p s b i).2 (outputDir p (delta s b).1 i) =
      some (.north μ (.returnPath (transitionOf p s b) (i.val + 1))) := by
  have hneq : inputDir p (delta s b).1 i ≠
      outputDir p (delta s b).1 i := return_no_reverse p (delta s b).1 i
  have hpatch : ¬(crossesIn p (delta s b).1 i = true ∧
      outputDir p (delta s b).1 i = yp) := by
    rintro ⟨hc,he⟩
    have hd : inputDir p (delta s b).1 i = yp :=
      crossing_in_input_dir p (delta s b).1 i hc
    exact hneq (hd.trans he.symm)
  simp only [inputDir,outputDir] at hneq hpatch
  simp only [successor,hi,↓reduceDIte] at hneq hpatch
  have hneq' :
      Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (returnPoint p (delta s b).1 ⟨i.val + 1, hi⟩) ≠
      Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (predecessor p (delta s b).1 i) := by
    intro he
    exact hneq he.symm
  simp [returnMove,changedReturnTile,returnTile,outputDir,
    hn,hneq',hpatch,successor,hi]

theorem ordinary_other_empty (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hn : crossesDown p (delta s b).1 i = false)
    (d : Direction 3)
    (hout : d ≠ outputDir p (delta s b).1 i)
    (hin : d ≠ inputDir p (delta s b).1 i) :
    (returnMove μ p s b i).2 d = none := by
  have hpatch : ¬(crossesIn p (delta s b).1 i = true ∧ d = yp) := by
    rintro ⟨hc,he⟩
    have hd : inputDir p (delta s b).1 i = yp :=
      crossing_in_input_dir p (delta s b).1 i hc
    exact hin (he.trans hd.symm)
  simp only [inputDir,outputDir] at hout hin
  simp [returnMove,changedReturnTile,returnTile,hn,hout,hin,hpatch]

theorem ordinary_neighbor_raw (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hi : i.val + 1 < (returnPoints p w).length)
    (hn : crossesDown p w i = false) :
    nbr (shiftedReturnPos w (returnPoint p w i))
      (outputDir p w i) =
      shiftedReturnPos w (returnPoint p w ⟨i.val + 1, hi⟩) := by
  ext k
  fin_cases k <;> cases p <;> cases w <;> decide +revert

theorem ordinary_neighbor_next (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hn : crossesDown p (delta s b).1 i = false) :
    nbr (returnMove μ p s b i).1 (outputDir p (delta s b).1 i) =
      (returnMove μ p s b ⟨i.val + 1, hi⟩).1 := by
  simpa [returnMove,shiftedReturnPos] using
    ordinary_neighbor_raw p (delta s b).1 i hi hn

/-- One non-bridge source return edge under the actual typed DELAY family.
The route induction supplies the occupied predecessor and vacant successor. -/
theorem ordinary_return_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hn : crossesDown p (delta s b).1 i = false)
    (occupied : Finset (Position 3))
    (hprev : nbr (returnMove μ p s b i).1
      (inputDir p (delta s b).1 i) ∈ occupied)
    (hvacant : (returnMove μ p s b ⟨i.val + 1, hi⟩).1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨returnMove μ p s b i, outputDir p (delta s b).1 i,
        returnMove μ p s b ⟨i.val + 1, hi⟩⟩ := by
  refine ⟨ordinary_neighbor_next μ p s b i hi hn,hvacant,?_,?_⟩
  · have hface := ordinary_output_face μ p s b i hi hn
    have hdir : outputDir p (delta s b).1 i =
        Tile.Construction.Passes.Fan.StructuralGuide.toward
          (returnPoint p (delta s b).1 i)
          (returnPoint p (delta s b).1 ⟨i.val + 1, hi⟩) := by
      simp [outputDir,successor,hi]
    have hnextIn : crossesIn p (delta s b).1
        ⟨i.val + 1, hi⟩ = false := by
      rw [← crossing_next_iff p (delta s b).1 i hi]
      exact hn
    simp only [indexedIncoming,hface,hpositive,↓reduceIte]
    ext tile
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      ((outputDir p (delta s b).1 i).opposite,
        some (.north μ (.returnPath (transitionOf p s b) (i.val+1)))) tile]
    rw [hstock,hdir]
    rw [← Tile.Construction.Family.Family.mem_fibre,
      delayFamily_returnPath_succ_fibre μ p s b i hi hnextIn]
  · intro d hne
    by_cases hp : d = inputDir p (delta s b).1 i
    · left
      subst d
      exact hprev
    · right
      have hnone := ordinary_other_empty μ p s b i hn d hne hp
      simp [indexedIncoming,hnone]

theorem nativeReturnPath_positions (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (nativeReturnPath μ p s b).map Prod.fst =
      sourceReturnPositions p (delta s b).1 := by
  simp only [nativeReturnPath_eq_chunks,sourceReturnPositions,
    List.map_flatMap]
  congr 1
  funext i
  by_cases hc : crossesDown p (delta s b).1 i = true <;>
    simp [returnChunk,hc,returnMove,returnBridge,
      shiftedReturnPos,bridgePos]

/-- The four source return polylines (parity × written bit) have no repeated
physical positions after the one bridge is inserted. This bounded geometry
check does not inspect stock tiles or driver states. -/
theorem sourceReturnPositions_nodup (p : Parity) (w : Bool) :
    (sourceReturnPositions p w).Nodup := by
  cases p <;> cases w <;> decide +revert

/-- Freshness for the actual typed native return path. The bounded check
above concerns only the four source polylines; this transports it to the
driver's physical placements without evaluating their tile labels. -/
theorem nativeReturnPath_positions_nodup (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    ((nativeReturnPath μ p s b).map Prod.fst).Nodup := by
  rw [nativeReturnPath_positions]
  exact sourceReturnPositions_nodup p (delta s b).1

theorem returnSuffix_zero (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    returnSuffix μ p s b 0 = nativeReturnPath μ p s b := by
  rw [nativeReturnPath_eq_chunks]
  simp [returnSuffix]

theorem returnSuffix_cons (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (k : Nat)
    (hk : k < (returnPoints p (delta s b).1).length) :
    returnSuffix μ p s b k =
      returnChunk μ p s b ⟨k,hk⟩ ++
        returnSuffix μ p s b (k+1) := by
  unfold returnSuffix
  have hlen : k < (List.finRange
      (returnPoints p (delta s b).1).length).length := by
    simpa using hk
  rw [List.drop_eq_getElem_cons hlen]
  simp [List.getElem_finRange]

theorem returnSuffix_head (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (k : Nat)
    (hk : k < (returnPoints p (delta s b).1).length) :
    ∃ tail, returnSuffix μ p s b k =
      returnMove μ p s b ⟨k,hk⟩ :: tail := by
  rw [returnSuffix_cons μ p s b k hk]
  by_cases hc : crossesDown p (delta s b).1 ⟨k,hk⟩ = true
  · refine ⟨returnBridge μ p s b :: returnSuffix μ p s b (k+1),?_⟩
    simp [returnChunk,hc]
  · have hc0 : crossesDown p (delta s b).1 ⟨k,hk⟩ = false := by
      cases h : crossesDown p (delta s b).1 ⟨k,hk⟩ <;> simp_all
    refine ⟨returnSuffix μ p s b (k+1),?_⟩
    simp [returnChunk,hc0]

theorem tail_vacant_after_insert
    (A : Finset (Position 3)) (current : PhysicalMove 3 Label)
    (rest : List (PhysicalMove 3 Label))
    (hvac : ∀ m ∈ current :: rest, m.1 ∉ A)
    (hnodup : ((current :: rest).map Prod.fst).Nodup) :
    ∀ m ∈ rest, m.1 ∉ insert current.1 A := by
  intro m hm hmem
  rw [Finset.mem_insert] at hmem
  rcases hmem with he | hA
  · have hnd : (current.1 :: rest.map Prod.fst).Nodup := by
      simpa using hnodup
    have hhead := (List.nodup_cons.mp hnd).1
    apply hhead
    exact List.mem_map.mpr ⟨m,hm,he⟩
  · exact hvac m (List.mem_cons_of_mem current hm) hA

theorem tail_positions_nodup
    (current : PhysicalMove 3 Label)
    (rest : List (PhysicalMove 3 Label))
    (hnodup : ((current :: rest).map Prod.fst).Nodup) :
    (rest.map Prod.fst).Nodup := by
  have hnd : (current.1 :: rest.map Prod.fst).Nodup := by
    simpa using hnodup
  exact (List.nodup_cons.mp hnd).2

theorem next_input_after_ordinary (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hn : crossesDown p (delta s b).1 i = false) :
    nbr (returnMove μ p s b ⟨i.val+1,hi⟩).1
      (inputDir p (delta s b).1 ⟨i.val+1,hi⟩) =
      (returnMove μ p s b i).1 := by
  have hdir : inputDir p (delta s b).1 ⟨i.val+1,hi⟩ =
      (outputDir p (delta s b).1 i).opposite := by
    simp only [inputDir,outputDir,return_next_predecessor,
      successor,hi,↓reduceDIte]
    exact (return_adjacent_opposite p (delta s b).1 i hi).symm
  rw [hdir,← ordinary_neighbor_next μ p s b i hi hn]
  exact nbr_nbr_opposite _ _

theorem next_input_after_bridge (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true) :
    nbr (returnMove μ p s b ⟨i.val+1,hi⟩).1
      (inputDir p (delta s b).1 ⟨i.val+1,hi⟩) =
      (returnBridge μ p s b).1 := by
  have hin := crossing_next_is_in p (delta s b).1 i hi hc
  have hdir : inputDir p (delta s b).1 ⟨i.val+1,hi⟩ = yp :=
    crossing_in_input_dir p (delta s b).1 ⟨i.val+1,hi⟩ hin
  rw [hdir,←bridge_down_neighbor_next μ p s b i hi hc]
  have hop : ym.opposite = yp := by decide
  rw [←hop]
  exact nbr_nbr_opposite _ _

/-- Route induction by remaining source indices. The single crossing adds
two placements inside one source-index step. -/
theorem returnSuffix_route_aux
    (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (r k : Nat)
    (hrem : k + r = (returnPoints p (delta s b).1).length)
    (hprev : ∀ hk : k < (returnPoints p (delta s b).1).length,
      nbr (returnMove μ p s b ⟨k,hk⟩).1
        (inputDir p (delta s b).1 ⟨k,hk⟩) ∈ occupied)
    (hvac : ∀ m ∈ returnSuffix μ p s b k, m.1 ∉ occupied)
    (hnodup : ((returnSuffix μ p s b k).map Prod.fst).Nodup) :
    RouteOK S (canonicalIndex S.tileSet) occupied
      (returnSuffix μ p s b k) := by
  induction r generalizing k occupied with
  | zero =>
      have hkN : k = (returnPoints p (delta s b).1).length := by omega
      subst k
      unfold returnSuffix
      have hdrop : (List.finRange
          (returnPoints p (delta s b).1).length).drop
          (returnPoints p (delta s b).1).length = [] := by
        apply List.drop_eq_nil_of_le
        simp
      rw [hdrop]
      trivial
  | succ r ih =>
      have hk : k < (returnPoints p (delta s b).1).length := by omega
      let i : Fin (returnPoints p (delta s b).1).length := ⟨k,hk⟩
      rw [returnSuffix_cons μ p s b k hk] at hvac hnodup ⊢
      by_cases hc : crossesDown p (delta s b).1 i = true
      · have hchunk : returnChunk μ p s b i =
            [returnMove μ p s b i,returnBridge μ p s b] := by
          simp [returnChunk,hc]
        rw [hchunk] at hvac hnodup ⊢
        simp only [List.cons_append,List.nil_append] at hvac hnodup ⊢
        have hv0 : ∀ m ∈ returnMove μ p s b i ::
            returnBridge μ p s b :: returnSuffix μ p s b (k+1),
            m.1 ∉ occupied := hvac
        have hnd0 : ((returnMove μ p s b i ::
            returnBridge μ p s b :: returnSuffix μ p s b (k+1)).map
            Prod.fst).Nodup := hnodup
        have hlocal1 := crossing_down_bridge_localStep
          S hstock hpositive μ p s b i hc occupied
          (by simpa only [i,inputDir] using hprev hk)
          (hv0 (returnBridge μ p s b) (by simp))
        have hv1 := tail_vacant_after_insert occupied
          (returnMove μ p s b i)
          (returnBridge μ p s b :: returnSuffix μ p s b (k+1))
          hv0 hnd0
        have hnd1 := tail_positions_nodup
          (returnMove μ p s b i)
          (returnBridge μ p s b :: returnSuffix μ p s b (k+1)) hnd0
        by_cases hnext : k+1 < (returnPoints p (delta s b).1).length
        · let j : Fin (returnPoints p (delta s b).1).length :=
            ⟨k+1,hnext⟩
          obtain ⟨tail,hhead⟩ :=
            returnSuffix_head μ p s b (k+1) hnext
          have hlocal2 := bridge_next_localStep
            S hstock hpositive μ p s b i
            (by simpa [i] using hnext) hc
            (insert (returnMove μ p s b i).1 occupied)
            (Finset.mem_insert_self _ _)
            (by
              have heq : (⟨i.val+1, by simpa [i] using hnext⟩ : Fin _) =
                  j := Fin.ext (by simp [i,j])
              rw [heq]
              apply hv1
              right
              rw [hhead]
              exact List.Mem.head _)
          have hv2 := tail_vacant_after_insert
            (insert (returnMove μ p s b i).1 occupied)
            (returnBridge μ p s b) (returnSuffix μ p s b (k+1))
            hv1 hnd1
          have hnd2 := tail_positions_nodup
            (returnBridge μ p s b) (returnSuffix μ p s b (k+1)) hnd1
          have hprevNext : ∀ hk' : k+1 <
              (returnPoints p (delta s b).1).length,
              nbr (returnMove μ p s b ⟨k+1,hk'⟩).1
                (inputDir p (delta s b).1 ⟨k+1,hk'⟩) ∈
                insert (returnBridge μ p s b).1
                  (insert (returnMove μ p s b i).1 occupied) := by
            intro hk'
            have he := next_input_after_bridge μ p s b i
              (by simpa [i] using hk') hc
            rw [show (⟨k+1,hk'⟩ : Fin _) =
                ⟨i.val+1,by simpa [i] using hk'⟩ from Fin.ext (by simp [i])]
            rw [he]
            exact Finset.mem_insert_self _ _
          have hrec := ih
            (insert (returnBridge μ p s b).1
              (insert (returnMove μ p s b i).1 occupied)) (k+1)
            (by omega) hprevNext hv2 hnd2
          rw [hhead] at hrec ⊢
          exact ⟨⟨ym,hlocal1⟩,⟨⟨ym,hlocal2⟩,hrec⟩⟩
        · have hkN : k+1 = (returnPoints p (delta s b).1).length := by
            omega
          have hsuf : returnSuffix μ p s b (k+1) = [] := by
            rw [hkN]
            unfold returnSuffix
            have hdrop : (List.finRange
                (returnPoints p (delta s b).1).length).drop
                (returnPoints p (delta s b).1).length = [] := by
              apply List.drop_eq_nil_of_le
              simp
            rw [hdrop]
            rfl
          rw [hsuf]
          exact ⟨⟨ym,hlocal1⟩,trivial⟩
      · have hc0 : crossesDown p (delta s b).1 i = false := by
          cases h : crossesDown p (delta s b).1 i <;> simp_all
        have hchunk : returnChunk μ p s b i = [returnMove μ p s b i] := by
          simp [returnChunk,hc0]
        rw [hchunk] at hvac hnodup ⊢
        simp only [List.singleton_append] at hvac hnodup ⊢
        by_cases hnext : k+1 < (returnPoints p (delta s b).1).length
        · let j : Fin (returnPoints p (delta s b).1).length :=
            ⟨k+1,hnext⟩
          obtain ⟨tail,hhead⟩ :=
            returnSuffix_head μ p s b (k+1) hnext
          have hnextVac : (returnMove μ p s b j).1 ∉ occupied := by
            apply hvac
            right
            rw [hhead]
            exact List.Mem.head _
          have hlocal := ordinary_return_localStep
            S hstock hpositive μ p s b i
            (by simpa [i] using hnext) hc0 occupied
            (by simpa [i] using hprev hk) hnextVac
          have hv1 := tail_vacant_after_insert occupied
            (returnMove μ p s b i) (returnSuffix μ p s b (k+1))
            hvac hnodup
          have hnd1 := tail_positions_nodup
            (returnMove μ p s b i) (returnSuffix μ p s b (k+1))
            hnodup
          have hprevNext : ∀ hk' : k+1 <
              (returnPoints p (delta s b).1).length,
              nbr (returnMove μ p s b ⟨k+1,hk'⟩).1
                (inputDir p (delta s b).1 ⟨k+1,hk'⟩) ∈
                insert (returnMove μ p s b i).1 occupied := by
            intro hk'
            have he := next_input_after_ordinary μ p s b i
              (by simpa [i] using hk') hc0
            rw [show (⟨k+1,hk'⟩ : Fin _) =
                ⟨i.val+1,by simpa [i] using hk'⟩ from Fin.ext (by simp [i])]
            rw [he]
            exact Finset.mem_insert_self _ _
          have hrec := ih
            (insert (returnMove μ p s b i).1 occupied) (k+1)
            (by omega) hprevNext hv1 hnd1
          rw [hhead] at hrec ⊢
          exact ⟨⟨outputDir p (delta s b).1 i,
            by simpa [j,i] using hlocal⟩,hrec⟩
        · have hkN : k+1 = (returnPoints p (delta s b).1).length := by
            omega
          have hsuf : returnSuffix μ p s b (k+1) = [] := by
            rw [hkN]
            unfold returnSuffix
            have hdrop : (List.finRange
                (returnPoints p (delta s b).1).length).drop
                (returnPoints p (delta s b).1).length = [] := by
              apply List.drop_eq_nil_of_le
              simp
            rw [hdrop]
            rfl
          rw [hsuf]
          trivial

theorem nativeReturnPath_route
    (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3))
    (hcut : ReturnPathCut μ p s b B) :
    RouteOK S (canonicalIndex S.tileSet) B
      (nativeReturnPath μ p s b) := by
  have hzero := returnSuffix_zero μ p s b
  have hnd := nativeReturnPath_positions_nodup μ p s b
  have hprev : ∀ hk : 0 < (returnPoints p (delta s b).1).length,
      nbr (returnMove μ p s b ⟨0,hk⟩).1
        (inputDir p (delta s b).1 ⟨0,hk⟩) ∈ B := by
    intro hk
    simpa [ReturnPathCut,firstReturnIndex] using hcut.1
  have hv : ∀ m ∈ returnSuffix μ p s b 0, m.1 ∉ B := by
    rw [returnSuffix_zero]
    exact hcut.2
  have h := returnSuffix_route_aux S hstock hpositive μ p s b B
    (returnPoints p (delta s b).1).length 0 (by omega) hprev
    hv
    (by simpa [returnSuffix_zero] using hnd)
  simpa [returnSuffix_zero] using h

theorem return_route_splice (S : System 3 Label)
    (index : PortIndex 3 Label) (A : Finset (Position 3))
    (pre : List (PhysicalMove 3 Label))
    (sentinel : PhysicalMove 3 Label)
    (post : List (PhysicalMove 3 Label))
    (hpre : RouteOK S index A (pre ++ [sentinel]))
    (hpost : RouteOK S index (occupiedAfter A pre)
      (sentinel :: post)) :
    RouteOK S index A (pre ++ sentinel :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
      cases pre with
      | nil => exact ⟨hpre.1,hpost⟩
      | cons c rest =>
          exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

/-- Append the native return path to any certified source preRoute ending at
the parity-selected terminal producer. The same splice is used by both station
parities; the caller still supplies its physical preRoute cut. -/
theorem fullReturnPrefix_route
    (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (preRoute : List (PhysicalMove 3 Label))
    (hsplit : preRoute = preRoute.dropLast ++ [lastTerminal μ p s b])
    (A : Finset (Position 3))
    (hpre : RouteOK S (canonicalIndex S.tileSet) A
      (preRoute))
    (hT4 : (penultimateTerminal μ p s b).1 ∈
      occupiedAfter A (preRoute).dropLast)
    (hcut : ReturnPathCut μ p s b
      (insert (lastTerminal μ p s b).1
        (occupiedAfter A (preRoute).dropLast))) :
    RouteOK S (canonicalIndex S.tileSet) A
      (preRoute ++ nativeReturnPath μ p s b) := by
  let pre := (preRoute).dropLast
  let t5 := lastTerminal μ p s b
  let B := occupiedAfter A pre
  have hpre' : RouteOK S (canonicalIndex S.tileSet) A
      (pre ++ [t5]) := by
    change RouteOK S (canonicalIndex S.tileSet) A (preRoute.dropLast ++ [lastTerminal μ p s b])
    rw [←hsplit]
    exact hpre
  have h0 : 0 < (returnPoints p (delta s b).1).length :=
    (firstReturnIndex p (delta s b).1).isLt
  have hfirstMem : firstReturn μ p s b ∈
      nativeReturnPath μ p s b := by
    obtain ⟨tail,hhead⟩ := returnSuffix_head μ p s b 0 h0
    rw [returnSuffix_zero] at hhead
    have heq : returnMove μ p s b ⟨0,h0⟩ =
        firstReturn μ p s b := by rfl
    rw [heq] at hhead
    rw [hhead]
    exact List.Mem.head _
  have hfirstVac : (firstReturn μ p s b).1 ∉ B := by
    intro hm
    exact hcut.2 (firstReturn μ p s b) hfirstMem
      (Finset.mem_insert_of_mem hm)
  have hlocal := terminal_returnHead_localStep_parity
    S hstock hpositive μ p s b B hT4 hfirstVac
  have hroute := nativeReturnPath_route S hstock hpositive
    μ p s b (insert t5.1 B) hcut
  obtain ⟨tail,hhead⟩ := returnSuffix_head μ p s b 0 h0
  rw [returnSuffix_zero] at hhead
  have hfirst : returnMove μ p s b ⟨0,h0⟩ =
      firstReturn μ p s b := by
    rfl
  rw [hfirst] at hhead
  have hpost : RouteOK S (canonicalIndex S.tileSet) B
      (t5 :: nativeReturnPath μ p s b) := by
    rw [hhead] at hroute ⊢
    exact ⟨⟨xp,hlocal⟩,hroute⟩
  have hspliced := return_route_splice S
    (canonicalIndex S.tileSet) A pre t5
    (nativeReturnPath μ p s b) hpre' hpost
  have hshape : preRoute ++ nativeReturnPath μ p s b =
      pre ++ t5 :: nativeReturnPath μ p s b := by
    change preRoute ++ nativeReturnPath μ p s b = _
    calc
      preRoute ++ nativeReturnPath μ p s b =
          (preRoute.dropLast ++ [lastTerminal μ p s b]) ++ nativeReturnPath μ p s b :=
        congrArg (fun xs => xs ++ nativeReturnPath μ p s b) hsplit
      _ = _ := by simp [pre,t5,List.append_assoc]
  rw [hshape]
  exact hspliced

end Tile.Construction.Passes.Delay.ReturnRoute



end

-- source: Tile.Construction.Passes.Delay.LoRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.LoRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

theorem loInternalLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isLoInternal l = false) (hg : isLoInternal g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

theorem loInternalLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isLoInternal l = false)
    (hg : isLoInternal g = true) : False :=
  loInternalLabel_ne l g hl hg (Option.some.inj he)

theorem noLoInternal_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isLoInternal g₁ = false) (h₂ : isLoInternal g₂ = false) :
    NoLoInternal (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noLoInternal_readerTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role) :
    NoLoInternal (readerTile μ p s b r) := by
  intro e g hg he
  cases r <;> simp only [readerTile] at he <;>
    split_ifs at he <;> first
      | exact loInternalLabel_false he rfl hg
      | contradiction

theorem noLoInternal_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoLoInternal (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noLoInternal_tile2 <;> simp [isLoInternal]

theorem noLoInternal_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoLoInternal (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noLoInternal_tile2 <;> simp [isLoInternal]

theorem noLoInternal_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoLoInternal (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noLoInternal_tile2 <;> simp [isLoInternal]

theorem noLoInternal_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoLoInternal (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noLoInternal_tile2 <;> simp [isLoInternal]

theorem noLoInternal_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoLoInternal (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noLoInternal_tile2 <;> simp [isLoInternal]

theorem noLoInternal_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoLoInternal x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noLoInternal_tile2 <;> simp [isLoInternal]

theorem noLoInternal_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoLoInternal x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noLoInternal_tile2 <;> simp [isLoInternal]

theorem noLoInternal_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoLoInternal x.2 := by
  cases p
  · simp [rawStorePiece, noLoInternal_startTile, noLoInternal_bridgeStartTile,
      noLoInternal_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noLoInternal_northRunTile μ .even s b i
    · exact noLoInternal_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noLoInternal_startTile, noLoInternal_startSecondTile,
      noLoInternal_bridgeStartTile, noLoInternal_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noLoInternal_northRunTile μ .odd s b i
    · exact noLoInternal_oddTerminal μ .odd s b (a, t) h

theorem noLoInternal_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoLoInternal t) :
    NoLoInternal (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact loInternalLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noLoInternal_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoLoInternal x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoLoInternal t := noLoInternal_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noLoInternal_tile2 <;> simp [isLoInternal]
    · simpa only [hbridge] using noLoInternal_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noLoInternal_changedStoreTile μ p s b q t ht

theorem noLoInternal_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k) :
    NoLoInternal (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isLoInternal l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i =>
    apply serialTile_ne_face
    · exact exclude _ rfl
    · intro n; apply exclude; cases k <;> rfl
    · intro d l hf hd
      cases k with
      | idle phase => simp [prefixFinal] at hf; obtain ⟨rfl, rfl⟩ := hf; exact exclude _ rfl
      | deposit phase bit first final =>
        cases final <;> simp [prefixFinal] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;> exact exclude _ rfl
      | dormant => simp [prefixFinal] at hf
  | tailFork h =>
    intro he
    simp only [roleTile,tailForkTile] at he
    split_ifs at he <;> first
      | exact loInternalLabel_false he rfl hg
      | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile,middleForkTile] at he
    split_ifs at he <;> first
      | exact loInternalLabel_false he rfl hg
      | contradiction
  | lowerFirst h i =>
    exact serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
      (some (xm,.west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | lowerMiddle h i =>
    exact serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
      (some (xm,.west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | west h i =>
    intro he
    simp only [roleTile,Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at he
    cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw,Option.map_some] at he
      exact loInternalLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp,nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

theorem noLoInternal_guideTile (μ : Mode) (p : Parity)
    (s : DState) (i : Fin 63) : NoLoInternal (guideTile μ p s i) := by
  intro e g hg he
  simp only [guideTile] at he
  split_ifs at he <;> first
    | exact loInternalLabel_false he rfl hg
    | contradiction

theorem noLoInternal_forkTile (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) : NoLoInternal (forkTile μ p s b) := by
  intro e g hg he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact loInternalLabel_false he rfl hg
    | contradiction

/-- Every final return step points east, uniformly in its finite source
path index. This prevents a return emitter from becoming an LO receiver. -/
theorem return_final_output_east (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hi : ¬ i.val + 1 < (returnPoints p w).length) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i) (successor p w i) = xp := by
  have he : i.val = (returnPoints p w).length - 1 := by omega
  cases p <;> cases w <;>
    simp [returnPoint,successor,hi,he,returnPoints,evenReturnPoints,
      oddReturnPoints,sourceStoreY,Tile.Construction.Passes.Fan.StructuralGuide.toward,xp]

theorem returnTile_no_loInternal_xm (μ ν : Mode) (p q : Parity)
    (s next : DState) (b : Bool) (level : Nat)
    (i : Fin (returnPoints p (delta s b).1).length) :
    returnTile μ p s b i xm ≠ some (.north ν (.lo q next level)) := by
  intro hf
  simp only [returnTile] at hf
  split_ifs at hf with hinput hout hinternal
  · simp at hf
  · simp at hf
  · have he := return_final_output_east p (delta s b).1 i hinternal
    rw [he] at hout
    exact (by decide : xm ≠ xp) hout

theorem changedReturn_no_loInternal_xm (μ ν : Mode) (p q : Parity)
    (s next : DState) (b : Bool) (level : Nat)
    (i : Fin (returnPoints p (delta s b).1).length) :
    changedReturnTile μ p s b i xm ≠ some (.north ν (.lo q next level)) := by
  simpa [changedReturnTile,xm,ym,yp] using
    returnTile_no_loInternal_xm μ ν p q s next b level i

theorem oddLoTail_normalized (μ : Mode) (s : DState) (b : Bool) :
    (oddLoTail μ .odd s b).map (fun (q,t) =>
      (q,changedLoTile μ .odd s b q t)) =
      [oddLoMove μ (delta s b).2] := by
  simp only [oddLoTail,List.map_cons,List.map_nil]
  congr 2
  funext e
  simp [changedLoTile,oddLoMove,tile2]
  split_ifs <;> simp_all [xm,xp,zp]

theorem nativeReturn_no_loInternal_xm (μ ν : Mode) (p q : Parity)
    (s next : DState) (b : Bool) (level : Nat) (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPath μ p s b) :
    x.2 xm ≠ some (.north ν (.lo q next level)) := by
  obtain ⟨i,_,hx⟩ := List.mem_flatMap.mp hx
  by_cases hc : crossesDown p (delta s b).1 i = true
  · simp only [hc,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact changedReturn_no_loInternal_xm μ ν p q s next b level i
    · simp [returnBridge,tile2,xm,yp,ym]
  · simp [hc] at hx
    subst x
    exact changedReturn_no_loInternal_xm μ ν p q s next b level i

/-- The complete patched source LO list, in source order. -/
theorem loTail_normalized (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((if p == .odd then oddLoTail μ p s b else evenLoTail μ p s b).map
      (fun (q,t) => (q,changedLoTile μ p s b q t))) =
    (List.finRange (loCount p)).map (loMove μ p (delta s b).2) := by
  set_option backward.isDefEq.respectTransparency false in
    cases p <;> simp [loCount,evenLoTail,oddLoTail,List.finRange_succ,List.map_cons,List.map_nil,
        loMove]
    all_goals repeat' apply And.intro
    all_goals funext e <;>
      simp [changedLoTile,tile2,pos] <;> split_ifs <;> simp_all [xm,xp,zp]

theorem loTail_receiver (μ ν : Mode) (p p₀ : Parity)
    (s next : DState) (b : Bool) (i : Fin (loCount p₀)) (x : PhysicalMove 3 Label)
    (hx : x ∈ ((if p == .odd then oddLoTail μ p s b
      else evenLoTail μ p s b).map fun (q,t) =>
        (q,changedLoTile μ p s b q t)))
    (hf : x.2 xm = some (.north ν (.lo p₀ next i.val))) :
    x.2 = (loMove ν p₀ next i).2 := by
  rw [loTail_normalized] at hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  cases p₀ <;> fin_cases i <;> cases p <;> fin_cases j <;>
    simp_all [loMove,loCount,tile2,xm,xp]

/-- The complete operational family has exactly the intended odd LO receiver;
state transitions with the same target share one physical tile. -/
theorem delayFamily_lo_fibre (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (loCount p₀)) :
    delayFamily.fibre xm (some (.north μ (.lo p₀ (delta s b).2 i.val))) =
      {(loMove μ p₀ (delta s b).2 i).2} := by
  have hwire : isLoInternal (.north μ (.lo p₀ (delta s b).2 i.val)) = true := by
    cases p₀ <;> fin_cases i <;> rfl
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    apply Finset.mem_singleton.mpr
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨ν,p,u,c,q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
      simp only [stationPiece,nativeStationPiece,List.mem_append,
        List.mem_singleton] at hq
      rcases hq with (((hr | hs) | ht) | hg) | hf₀
      · obtain ⟨r,_,he⟩ := List.mem_map.mp hr
        have he' := congrArg Prod.snd he
        exact False.elim (noLoInternal_readerTile ν p u c r xm _ hwire
          ((congrFun he' xm).trans hf))
      · exact False.elim (noLoInternal_nativeStorePiece ν p u c (q,t) hs xm _ hwire hf)
      · simp only [nativeReturnPiece,List.mem_append] at ht
        rcases ht with hp | hl
        · exact False.elim (nativeReturn_no_loInternal_xm ν μ p p₀ u
            (delta s b).2 c i.val (q,t) hp hf)
        · exact loTail_receiver ν μ p p₀ u (delta s b).2 c i (q,t) hl hf
      · obtain ⟨i,_,he⟩ := List.mem_map.mp hg
        exact False.elim (noLoInternal_guideTile ν p (delta u c).2 i xm _ hwire
          ((congrFun (congrArg Prod.snd he) xm).trans hf))
      · exact False.elim (noLoInternal_forkTile ν p u c xm _ hwire
          ((congrFun (congrArg Prod.snd hf₀).symm xm).trans hf))
    · obtain ⟨⟨⟨ν,p,u⟩,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
      change roleTile ν p (keyOf u.val) r = t at he
      exact False.elim (noLoInternal_roleTile ν p (keyOf u.val) r xm _ hwire
        (congrFun he xm |>.trans hf))
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    constructor
    · apply (mem_delayFamily_stock_iff _).mpr
      left
      apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p₀,s,b,(loMove μ p₀ (delta s b).2 i).1,?_⟩
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      apply List.mem_append_right
      change loMove μ p₀ (delta s b).2 i ∈ _
      rw [loTail_normalized]
      exact List.mem_map.mpr ⟨i,by simp,rfl⟩
    · simp [loMove,tile2,xm,xp]

/-- Every internal LO edge uses the same eastward source geometry and the
indexed full-family fibre, including both even edges in one statement. -/
theorem lo_internal_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (loCount p - 1)) (A : Finset (Position 3))
    (hprev : pos (7 - (loCount p : Int) + i.val) 1 0 ∈ A)
    (hvacant : (loMove μ p (delta s b).2
      ⟨i.val+1,by have h := i.isLt; omega⟩).1 ∉ A) :
    LocalStepOK S (canonicalIndex S.tileSet) A
      ⟨loMove μ p (delta s b).2 ⟨i.val,by have h := i.isLt; omega⟩,
        xp,loMove μ p (delta s b).2 ⟨i.val+1,by have h := i.isLt; omega⟩⟩ := by
  have hi : i.val+1 < loCount p := by have h := i.isLt; omega
  refine ⟨?_,hvacant,?_,?_⟩
  · ext k
    fin_cases k <;>
      simp [loMove,nbr,pos,Position.translate,Direction.step,Pi.single_apply,
        AxisSign.coefficient,xp] <;> omega
  · have hface : (loMove μ p (delta s b).2 ⟨i.val,by omega⟩).2 xp =
        some (.north μ (.lo p (delta s b).2 (i.val+1))) := by
      simp [loMove,tile2,xp,xm,hi]
    simp only [indexedIncoming,hface,hpositive,↓reduceIte]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet),hstock]
    change (t ∈ delayFamily.stock ∧ t xm =
      some (.north μ (.lo p (delta s b).2 (i.val+1)))) ↔ _
    rw [←Tile.Construction.Family.Family.mem_fibre,delayFamily_lo_fibre μ p s b ⟨i.val+1,hi⟩]
  · intro e he
    change e ≠ xp at he
    by_cases hin : e = xm
    · subst e
      left
      convert hprev using 1
      ext k
      fin_cases k <;>
        simp [loMove,nbr,pos,Position.translate,Direction.step,Pi.single_apply,
          AxisSign.coefficient,xm] <;> omega
    · right
      simp [indexedIncoming,loMove,tile2,hin,he]

/-- The one-cell odd and three-cell even LO tails use one indexed route
induction. The cut supplies only the previous return cell and LO vacancies. -/
theorem loPiece_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3))
    (hprev : pos (7 - (loCount p : Int)) 1 0 ∈ B)
    (hvacant : ∀ i : Fin (loCount p), (loMove μ p (delta s b).2 i).1 ∉ B) :
    RouteOK S (canonicalIndex S.tileSet) B (loPiece μ p (delta s b).2) := by
  set_option backward.isDefEq.respectTransparency false in
    let move := loNat μ p (delta s b).2
    have hstep : ∀ k, k+1 < loCount p → ∃ out,
        LocalStepOK S (canonicalIndex S.tileSet)
          (Tile.Construction.Passes.Delay.IndexedRoute.rangeOccupied B move k)
          ⟨move k,out,move (k+1)⟩ := by
      intro k hk
      let i : Fin (loCount p - 1) := ⟨k,by omega⟩
      have hp : pos (7 - (loCount p : Int) + i.val) 1 0 ∈
          Tile.Construction.Passes.Delay.IndexedRoute.rangeOccupied B move k := by
        by_cases hz : k = 0
        · subst k
          exact Finset.mem_union_left _ (by simpa [i] using hprev)
        · apply Finset.mem_union_right
          apply Finset.mem_image.mpr
          refine ⟨k-1,by simp; omega,?_⟩
          ext j
          fin_cases j <;>
            simp [move,loNat,Nat.mod_eq_of_lt (show k-1 < loCount p by omega),
              loMove,pos,i] <;> omega
      have hv : (loMove μ p (delta s b).2 ⟨i.val+1,by dsimp [i]; omega⟩).1 ∉
          Tile.Construction.Passes.Delay.IndexedRoute.rangeOccupied B move k := by
        intro hm
        rcases Finset.mem_union.mp hm with hb | hh
        · exact hvacant _ hb
        · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hh
          have hjk : j < k := Finset.mem_range.mp hj
          have hex := congrArg (fun q : Position 3 => q 0) he
          simp [move,loNat,Nat.mod_eq_of_lt (show j < loCount p by omega),
            loMove,pos,i] at hex
          omega
      refine ⟨xp,?_⟩
      have h := lo_internal_localStep S hstock hpositive μ p s b i _ hp hv
      simpa only [move,loNat,Nat.mod_eq_of_lt (show k < loCount p by omega),
        Nat.mod_eq_of_lt hk,i] using h
    have h := Tile.Construction.Passes.Delay.IndexedRoute.indexed_range_route S
        (canonicalIndex S.tileSet)
      move (Tile.Construction.Passes.Delay.IndexedRoute.rangeOccupied B move) (loCount p)
      (Tile.Construction.Passes.Delay.IndexedRoute.rangeOccupied_succ B move) hstep
      (loCount p) 0 (by omega)
    have heq : (List.range' 0 (loCount p)).map move = loPiece μ p (delta s b).2 := by
      cases p <;> simp [move,loNat,loPiece,loCount,List.range',List.finRange_succ,List.map_cons,
          List.map_nil]
    simpa [heq,Tile.Construction.Passes.Delay.IndexedRoute.rangeOccupied] using h

theorem last_return_normalized (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    returnMove μ p s b (lastReturnIndex p (delta s b).1) =
      (pos (7 - (loCount p : Int)) 1 0, tile2 xm (.north μ (.returnPath (transitionOf p s b)
        ((returnPoints p (delta s b).1).length - 1)))
        xp (.north μ (.lo p (delta s b).2 0))) := by
  apply Prod.ext
  · cases p <;> rcases Bool.eq_false_or_eq_true (delta s b).1 with hw | hw <;>
      simp [returnMove,lastReturnIndex,returnPoint,returnPoints,
        loCount,evenReturnPoints,oddReturnPoints,sourceStoreY,northShift,hw,pos]
  · funext e
    cases p <;> rcases Bool.eq_false_or_eq_true (delta s b).1 with hw | hw <;>
      simp [returnMove,lastReturnIndex,changedReturnTile,crossesDown,crossesIn,
        returnTile,returnPoint,predecessor,successor,returnPoints,
        loCount,evenReturnPoints,oddReturnPoints,sourceStoreY,hw,tile2,
        Tile.Construction.Passes.Fan.StructuralGuide.toward,xm,xp] <;> rfl

/-- The actual final native return tile forces the shared odd LO tile. Only
predecessor occupancy and vacancy of the destination are required at the cut. -/
theorem return_lo_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) (A : Finset (Position 3))
    (hprev : pos (6 - (loCount p : Int)) 1 0 ∈ A) (hvacant : pos (8 - (loCount p : Int)) 1 0 ∉ A) :
    LocalStepOK S (canonicalIndex S.tileSet) A
      ⟨returnMove μ p s b (lastReturnIndex p (delta s b).1),xp,
        loMove μ p (delta s b).2 ⟨0,by cases p <;> decide⟩⟩ := by
  rw [last_return_normalized]
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    cases p <;> fin_cases i <;> rfl
  · simpa only [loMove,Int.ofNat_zero,add_zero] using hvacant
  · simp only [indexedIncoming,tile2,show xp ≠ xm from by decide,
      ↓reduceIte,hpositive]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)]
    rw [hstock]
    change (t ∈ delayFamily.stock ∧ t xm =
      some (.north μ (.lo p (delta s b).2 0))) ↔ _
    rw [← Tile.Construction.Family.Family.mem_fibre,delayFamily_lo_fibre μ p s b
        ⟨0,by cases p <;> decide⟩]
  · intro e he
    by_cases hin : e = xm
    · subst e
      left
      convert hprev using 1
      congr 1
      funext i
      cases p <;> fin_cases i <;> rfl
    · right
      simp [indexedIncoming,tile2,hin,he]

theorem route_splice (S : System 3 Label)
    (index : PortIndex 3 Label) (A : Finset (Position 3))
    (pre : List (PhysicalMove 3 Label)) (sentinel : PhysicalMove 3 Label)
    (post : List (PhysicalMove 3 Label))
    (hpre : RouteOK S index A (pre ++ [sentinel]))
    (hpost : RouteOK S index (occupiedAfter A pre) (sentinel :: post)) :
    RouteOK S index A (pre ++ sentinel :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
    cases pre with
    | nil => exact ⟨hpre.1,hpost⟩
    | cons c rest => exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

/-- Splice either source LO tail after a certified return-ending prefix.
Only its predecessor and LO destinations are read from the prefix cut. -/
theorem fullLoPrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (preRoute : List (PhysicalMove 3 Label))
    (hsplit : preRoute = preRoute.dropLast ++
      [returnMove μ p s b (lastReturnIndex p (delta s b).1)])
    (A : Finset (Position 3))
    (hpre : RouteOK S (canonicalIndex S.tileSet) A preRoute)
    (hprev : pos (6 - (loCount p : Int)) 1 0 ∈ occupiedAfter A preRoute.dropLast)
    (hvacant : ∀ i : Fin (loCount p), (loMove μ p (delta s b).2 i).1 ∉
      occupiedAfter A preRoute.dropLast) :
    RouteOK S (canonicalIndex S.tileSet) A (preRoute ++ loPiece μ p (delta s b).2) := by
  set_option backward.isDefEq.respectTransparency false in
    let last := returnMove μ p s b (lastReturnIndex p (delta s b).1)
    let B := occupiedAfter A preRoute.dropLast
    have hcut : ∀ i : Fin (loCount p), (loMove μ p (delta s b).2 i).1 ∉ insert last.1 B := by
      intro i hm
      rcases Finset.mem_insert.mp hm with he | hb
      · dsimp [last] at he
        rw [last_return_normalized] at he
        cases p <;> fin_cases i <;> simp [loMove,loCount,pos] at he
      · exact hvacant i hb
    have htail := loPiece_route S hstock hpositive μ p s b (insert last.1 B)
      (by dsimp [last]; rw [last_return_normalized]; simp) hcut
    have hlocal := return_lo_localStep S hstock hpositive μ p s b B hprev
      (by simpa only [loMove,Int.ofNat_zero,add_zero] using
        hvacant ⟨0,by cases p <;> decide⟩)
    obtain ⟨tail,hhead⟩ : ∃ tail, loPiece μ p (delta s b).2 =
        loMove μ p (delta s b).2 ⟨0,by cases p <;> decide⟩ :: tail := by
      cases p <;> simp [loPiece,loCount,List.finRange_succ,List.map_cons,List.map_nil]
    have hpost : RouteOK S (canonicalIndex S.tileSet) B
        (last :: loPiece μ p (delta s b).2) := by
      rw [hhead] at htail ⊢
      exact ⟨⟨xp,hlocal⟩,htail⟩
    have hpre' : RouteOK S (canonicalIndex S.tileSet) A (preRoute.dropLast ++ [last]) := by
      change RouteOK S (canonicalIndex S.tileSet) A
        (preRoute.dropLast ++ [returnMove μ p s b (lastReturnIndex p (delta s b).1)])
      rw [←hsplit]
      exact hpre
    have h := route_splice S (canonicalIndex S.tileSet) A preRoute.dropLast last
      (loPiece μ p (delta s b).2) hpre' hpost
    have he : preRoute ++ loPiece μ p (delta s b).2 =
        preRoute.dropLast ++ last :: loPiece μ p (delta s b).2 := by
      calc
        _ = (preRoute.dropLast ++ [last]) ++ loPiece μ p (delta s b).2 :=
          congrArg (fun xs => xs ++ loPiece μ p (delta s b).2) hsplit
        _ = _ := by simp
    rwa [he]

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StoreCorner

end Tile.Construction.Passes.Delay.LoRoute



end

-- source: Tile.Construction.Passes.Delay.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Store Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.StoreRun Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnReceivers Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute Tile.Construction.Passes.Delay.GuideEntrance

open Tile.Construction.Passes.Delay.GuideFork Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Station Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Driver (driver readGuard exitGuard)

/-- The composed source phases are exactly the actual driver template. -/
theorem wholeStation_template (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    wholeStation μ p s b = (driver μ p).template s b := by
  rw [driver_template_decomposition,start_eq_cornerPrefix]
  simp only [wholeStation,throughGuide,throughLo,throughReturn,throughTerminal,
    beforeTerminal,nativeReturnPiece]
  rw [loTail_normalized]
  simp [loPiece,forkMove,List.append_assoc]

theorem positions_avoid_initial (p : Parity) (b w final : Bool) :
    (Tile.Construction.Passes.Delay.Positions.stationPositions p b w).all
      (fun q => decide (q ∉ ({readGuard b,exitGuard final,pos (-1) 1 0} : Finset (Position 3)))) =
          true := by
  cases p <;> cases b <;> cases w <;> cases final <;> decide

/-- Every actual station destination avoids the fixed initial blockers. -/
theorem station_initial_vacant (μ : Mode) (p : Parity) (s : DState) (b final : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ wholeStation μ p s b) :
    m.1 ∉ stationInitial μ p s b final := by
  have hp : m.1 ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b (delta s b).1 := by
    rw [←Tile.Construction.Passes.Delay.Positions.localMoves_positions μ p s b]
    apply List.mem_map.mpr
    refine ⟨m,?_,rfl⟩
    simpa only [wholeStation_template,driver] using hm
  have h := List.all_eq_true.mp (positions_avoid_initial p b (delta s b).1 final) m.1 hp
  simpa [stationInitial,driver,Finset.mem_insert,Finset.mem_union,or_assoc] using h

/-- The actual positioned station is injective before any environment is added. -/
theorem wholeStation_nodup (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((wholeStation μ p s b).map Prod.fst).Nodup := by
  rw [wholeStation_template]
  exact Tile.Construction.Passes.Delay.Positions.localMoves_positions_nodup μ p s b

/-- Any suffix cell stays vacant after its actual prefix: the source path is
injective and the initial blocker cut excludes that cell. -/
theorem suffix_vacant (A : Finset (Position 3))
    (pre tail : List (PhysicalMove 3 Label)) (m : PhysicalMove 3 Label)
    (hnd : ((pre ++ tail).map Prod.fst).Nodup) (hm : m ∈ tail) (hA : m.1 ∉ A) :
    m.1 ∉ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A pre := by
  induction pre generalizing A with
  | nil => exact hA
  | cons a pre ih =>
    have hn : a.1 ∉ (pre ++ tail).map Prod.fst ∧ ((pre ++ tail).map Prod.fst).Nodup := by
      simpa only [List.cons_append,List.map_cons,List.nodup_cons] using hnd
    apply ih (insert a.1 A) hn.2
    intro hmem
    rcases Finset.mem_insert.mp hmem with he | ha
    · apply hn.1
      rw [←he]
      exact List.mem_map.mpr ⟨m,List.mem_append_right pre hm,rfl⟩
    · exact hA ha

/-- Produce a whole suffix cut from the actual station's position facts. -/
theorem actual_suffix_vacant (μ : Mode) (p : Parity) (s : DState) (b final : Bool)
    (pre tail : List (PhysicalMove 3 Label))
    (hsplit : wholeStation μ p s b = pre ++ tail)
    (m : PhysicalMove 3 Label) (hm : m ∈ tail) :
    m.1 ∉ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter (stationInitial μ p s b final)
        pre := by
  apply suffix_vacant _ pre tail m
  · rw [←hsplit]
    exact wholeStation_nodup μ p s b
  · exact hm
  · apply station_initial_vacant μ p s b final m
    rw [hsplit]
    exact List.mem_append_right pre hm

theorem terminal_last_split (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    throughTerminal μ p s b = (throughTerminal μ p s b).dropLast ++
      [lastTerminal μ p s b] := by
  cases p <;> simp [throughTerminal,terminalMoves,evenTerminal,oddTerminal,
    lastTerminal,Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove,
    Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount,List.dropLast_append]

/-- The complete native return path follows the terminal cells at the actual
station cut. Its predecessor and all vacancies are derived from source order. -/
theorem throughReturn_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (throughReturn μ p s b) := by
  let A := stationInitial μ p s b final
  let pre := throughTerminal μ p s b
  have hs := terminal_last_split μ p s b
  have hocc : insert (lastTerminal μ p s b).1 (Tile.Construction.Passes.Delay.LoRoute.occupiedAfter
      A pre.dropLast) =
      Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A pre := by
    conv_rhs => change Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A
                    (throughTerminal μ p s b); rw [hs]
    simp [Tile.Construction.Passes.Delay.LoRoute.occupiedAfter,List.foldl_append,pre]
  apply fullReturnPrefix_route S hstock hpositive μ p s b pre hs A
    (throughTerminal_route S hstock hpositive μ p s b final)
  · change (penultimateTerminal μ p s b).1 ∈
      Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter A pre.dropLast
    rw [Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter]
    right
    cases p <;> simp [pre,throughTerminal,terminalMoves,evenTerminal,oddTerminal,
      penultimateTerminal,Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove,
      Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount,List.dropLast_append]
  · change ReturnPathCut μ p s b
      (insert (lastTerminal μ p s b).1 (Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A
          pre.dropLast))
    rw [hocc]
    constructor
    · have he : nbr (returnMove μ p s b ⟨0,by cases p <;> cases (delta s b).1 <;> decide⟩).1
          (Tile.Construction.Passes.Fan.StructuralGuide.toward
            (returnPoint p (delta s b).1 ⟨0,by cases p <;> cases (delta s b).1 <;> decide⟩)
            (predecessor p (delta s b).1 ⟨0,by cases p <;> cases (delta s b).1 <;> decide⟩)) =
          (lastTerminal μ p s b).1 := by
        cases p <;> by_cases hw : (delta s b).1 = true <;>
          simp [returnMove,returnPoints,evenReturnPoints,oddReturnPoints,sourceStoreY,returnPoint,
              predecessor,
            Tile.Construction.Passes.Fan.StructuralGuide.toward,lastTerminal,
            Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove,
            Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount,terminalMoves,
            evenTerminal,oddTerminal,patchMove,northShift,storeX,hw,pos,nbr] <;>
          decide
      have he' : nbr (returnMove μ p s b
          ⟨0,by cases p <;> cases (delta s b).1 <;> decide⟩).1
          (Tile.Construction.Passes.Fan.StructuralGuide.toward
            (returnPoint p (delta s b).1 ⟨0,by cases p <;> cases (delta s b).1 <;> decide⟩)
            (predecessor p (delta s b).1 ⟨0,by cases p <;> cases (delta s b).1 <;> decide⟩)) ∈
                Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A pre := by
        rw [he,←hocc]
        exact Finset.mem_insert_self _ _
      exact he'
    · intro m hm
      let tail := nativeReturnPath μ p s b ++ loPiece μ p (delta s b).2 ++
        guidePiece μ p (delta s b).2 ++ [forkMove μ p s b]
      have hshape : wholeStation μ p s b = pre ++ tail := by
        simp [wholeStation,throughGuide,throughLo,throughReturn,pre,tail,List.append_assoc]
      exact actual_suffix_vacant μ p s b final pre tail hshape m
        (by simp only [tail,List.mem_append]; exact Or.inl (Or.inl (Or.inl hm)))

/-- The source return ends in two ordinary placements, for either parity. -/
theorem return_last_two (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∃ pre, ∃ prev : PhysicalMove 3 Label,
      prev.1 = pos (6 - (loCount p : Int)) 1 0 ∧
      nativeReturnPath μ p s b = pre ++ [prev,
        returnMove μ p s b (lastReturnIndex p (delta s b).1)] := by
  let n := (returnPoints p (delta s b).1).length
  have hn : 2 ≤ n := by
    dsimp [n]
    cases p <;> cases (delta s b).1 <;> decide
  let i : Fin n := ⟨n-2,by omega⟩
  let j := lastReturnIndex p (delta s b).1
  have hi : n-2 < (List.finRange n).length := by simp; omega
  have hj : n-1 < (List.finRange n).length := by simp; omega
  have hd : (List.finRange n).drop (n-2) = [i,j] := by
    rw [List.drop_eq_getElem_cons hi]
    have he : n-2+1=n-1 := by omega
    rw [he,List.drop_eq_getElem_cons hj]
    have he' : n-1+1=n := by omega
    simp [he',i,j,lastReturnIndex,n]
  have hc (k : Fin n) (hk : k = i ∨ k = j) :
      returnChunk μ p s b k = [returnMove μ p s b k] := by
    have hx : crossesDown p (delta s b).1 k = false := by
      rcases hk with rfl | rfl <;> dsimp [i,j,n] <;>
        cases p <;> by_cases hw : (delta s b).1 = true <;>
        simp [crossesDown,lastReturnIndex,returnPoint,successor,
          returnPoints,evenReturnPoints,oddReturnPoints,sourceStoreY,hw]
    simp [returnChunk,hx]
  refine ⟨((List.finRange n).take (n-2)).flatMap (returnChunk μ p s b),
    returnMove μ p s b i,?_,?_⟩
  · dsimp [returnMove,i,n]
    cases p <;> by_cases hw : (delta s b).1 = true <;>
      simp [returnPoint,returnPoints,evenReturnPoints,oddReturnPoints,
        sourceStoreY,hw,northShift,loCount,pos]
  · rw [nativeReturnPath_eq_chunks]
    have he := List.take_append_drop (n-2) (List.finRange n)
    rw [hd] at he
    change (List.finRange n).flatMap _ = _
    rw [←he]
    simp [List.flatMap_append,hc i (Or.inl rfl),hc j (Or.inr rfl),j]

/-- The parity-selected LO tail follows at the actual station cut, with no
external predecessor or vacancy assumption. -/
theorem throughLo_route_proof (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (throughLo μ p s b) := by
  obtain ⟨retPre,prev,hprev,hret⟩ := return_last_two μ p s b
  let pre := throughReturn μ p s b
  let last := returnMove μ p s b (lastReturnIndex p (delta s b).1)
  have hs : pre = pre.dropLast ++ [last] := by
    simp [pre,throughReturn,hret,last,List.append_assoc]
  apply fullLoPrefix_route S hstock hpositive μ p s b pre hs
    (stationInitial μ p s b final) (throughReturn_route S hstock hpositive μ p s b final)
  · change pos (6 - (loCount p : Int)) 1 0 ∈
      Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter (stationInitial μ p s b final)
          pre.dropLast
    rw [Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter]
    right
    rw [←hprev]
    simp [pre,throughReturn,hret,List.append_assoc]
  · intro i
    let tail := last :: (loPiece μ p (delta s b).2 ++
      guidePiece μ p (delta s b).2 ++ [forkMove μ p s b])
    have hshape : wholeStation μ p s b = pre.dropLast ++ tail := by
      change (pre ++ loPiece μ p (delta s b).2) ++
        guidePiece μ p (delta s b).2 ++ [forkMove μ p s b] = _
      conv_lhs => rw [hs]
      simp [tail,List.append_assoc]
    apply actual_suffix_vacant μ p s b final pre.dropLast tail hshape
    simp [tail,loPiece]

end Tile.Construction.Passes.Delay.StationRoute



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.StationRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.Reader in
open Tile.Construction.Passes.Delay.ReaderRoute in
open Tile.Construction.Passes.Delay.Store in
open Tile.Construction.Passes.Delay.StorePrefix in
open Tile.Construction.Passes.Delay.StoreBridge in
open Tile.Construction.Passes.Delay.StoreCorner in
open Tile.Construction.Passes.Delay.StoreRun in
open Tile.Construction.Passes.Delay.StoreBridge0 in
open Tile.Construction.Passes.Delay.PassRouteRun in
open Tile.Construction.Passes.Delay.Return in
open Tile.Construction.Passes.Delay.ReturnIndexed in
open Tile.Construction.Passes.Delay.ReturnRoute in
open Tile.Construction.Passes.Delay.LoRoute in
open Tile.Construction.Passes.Delay.GuideEntrance in
open Tile.Construction.Passes.Delay.GuideFork in
open Tile.Construction.Passes.Delay.Guide in
open Tile.Construction.Passes.Delay.Station in
open Tile.Construction.Passes.Delay.Inventory in
open Tile.Construction.Passes.Delay.Driver (driver readGuard exitGuard) in
theorem solution :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool),
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (throughLo μ p s b) :=
  @Tile.Construction.Passes.Delay.StationRoute.throughLo_route_proof
end
