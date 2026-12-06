-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.ReturnConsistent.delayIdle_placed_positions_nodup
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:26:34.979042+00:00
-- url     : https://prove2.me/submissions/b07fa14b-6a44-47a3-a1d3-7ccb9471f055

import Definitions.hex_df.hex_a7.Def_Tile_Construction_Passes_Delay_ReturnConsistent
import Definitions.hex_63.hex_82.Def_Tile_Construction_Passes_Delay_SerialClassifier
import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Theorems.hex_1b.hex_30.Thm_Tile_Construction_Passes_Delay_PrefixIndexed_source_nodup

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

namespace Move

@[simp] theorem toPlacement_position (S : System d Label)
    (move : PhysicalMove (d := d) (Label := Label)) :
    (toPlacement S move).position = move.1 := rfl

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

-- source: Tile.Construction.Passes.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem translate_zero (p : Position d) : Position.translate 0 p = p := by
  funext i
  simp [Position.translate]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

theorem translate_origin_succ (k : ℕ) (p : Position d) :
    Position.translate (D.origin (k + 1)) p =
      Position.translate (D.origin k) (Position.translate D.shift p) := by
  funext i
  simp only [origin_succ, Position.translate_apply]
  ring

theorem translate_origin_add (i j : ℕ) (p : Position d) :
    Position.translate (D.origin (i + j)) p =
      Position.translate (D.origin i) (Position.translate (D.origin j) p) := by
  induction j generalizing p with
  | zero => simp [translate_zero]
  | succ j ih =>
      rw [← Nat.add_assoc, D.translate_origin_succ (i + j), ih, ← D.translate_origin_succ j]

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

theorem stations_length_lt (s : D.State) (w : List Bool) :
    ∀ t ∈ D.stations s w, t.2.2.length < w.length := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
      intro t ht
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp
      · have := ih (D.step s b) t ht
        simp only [List.length_cons]
        omega

@[simp] theorem lastStation_nil (s : D.State) (b : Bool) : D.lastStation s b [] = (s, b) := rfl

/-- Every placement of a row is a template entry of one of its stations at
that station's origin. -/
theorem mem_passSchedule (S : System d Label) (s : D.State) (w : List Bool)
    (pl : S.Placement) :
    pl ∈ D.passSchedule S s w ↔
      ∃ t ∈ D.stations s w, ∃ q ∈ D.template t.1 t.2.1,
        pl = Move.toPlacement S (translateMove (D.origin t.2.2.length) q) := by
  induction w generalizing s with
  | nil => simp [passSchedule]
  | cons b w ih =>
      rw [passSchedule_cons, List.mem_append, ih, stations_cons]
      constructor
      · rintro (h | ⟨t, ht, q, hq, rfl⟩)
        · simp only [stationSchedule, placed, List.mem_map] at h
          obtain ⟨m, ⟨q, hq, rfl⟩, rfl⟩ := h
          exact ⟨(s, b, w), List.mem_cons_self, q, hq, rfl⟩
        · exact ⟨t, List.mem_cons_of_mem _ ht, q, hq, rfl⟩
      · rintro ⟨t, ht, q, hq, rfl⟩
        rw [List.mem_cons] at ht
        rcases ht with rfl | ht
        · left
          simp only [stationSchedule, placed, List.mem_map]
          exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        · right
          exact ⟨t, ht, q, hq, rfl⟩

end Driver

end Tile.Construction.Passes.Driver



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

theorem fibre_union (F G : Family Label) (e : Direction 3) (p : GluePort Label) :
    (F.union G).fibre e p = F.fibre e p ∪ G.fibre e p := by
  simp only [fibre, stock_union, Finset.filter_union]

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Passes.Delay.West
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.West

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

theorem west_faces (μ : Mode) (p : Parity) (k : DKey) (i : Fin 30) :
    westTile μ p k i xp = some (label μ p k (incoming i)) ∧
    westTile μ p k i xm = some (label μ p k (outgoing i)) := by
  constructor <;> simp [westTile, xp, xm]

theorem west_edge_matches (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin 30) (hi : i.val + 1 < 30) :
    westTile μ p k i xm =
      westTile μ p k ⟨i.val + 1, hi⟩ xp := by
  rw [(west_faces μ p k i).2, (west_faces μ p k ⟨i.val + 1, hi⟩).1]
  simp [incoming, outgoing, hi]

theorem west_last_out (μ : Mode) (p : Parity) (k : DKey) :
    westTile μ p k ⟨29, by omega⟩ xm = some (label μ p k .arrive) := by
  simpa [outgoing] using (west_faces μ p k ⟨29, by omega⟩).2

end Tile.Construction.Passes.Delay.West



end

-- source: Tile.Construction.Passes.Fan.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

/-- Axis interpolation keeps the first coordinate between its endpoints. -/
theorem axisSegment_x_between (a b q : Pt) (hq : q ∈ axisSegment a b) :
    min a.1 b.1 ≤ q.1 ∧ q.1 ≤ max a.1 b.1 := by
  by_cases hx0 : b.1 - a.1 = 0
  · have hab : a.1 = b.1 := by omega
    by_cases hy0 : b.2.1 - a.2.1 = 0
    · have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
          (a.1, a.2.1,
            a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1) * ((i + 1 : Nat) : Int))) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1,
            a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
  · by_cases hp : 0 < b.1 - a.1
    · have hablt : a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
          (a.1 + ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn : i < (b.1 - a.1).natAbs := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
      omega
    · have hneg : b.1 - a.1 < 0 := by omega
      have hablt : ¬a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun (i : Nat) =>
          (a.1 + (-1 + -(i : Int)), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [show b.1 - a.1 = -(a.1 - b.1) by ring, Int.natAbs_neg,
        Int.natAbs_of_nonneg (by omega)] at hn'
      omega

end Tile.Construction.Passes.Fan.StructuralGuide

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralExcursion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralStore

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralReader

end Tile.Construction.Passes.Fan.Station



end

-- source: Tile.Construction.Passes.Delay.WestReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.WestReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West

theorem incomingCode_incoming (i : Fin 30) :
    incomingCode (incoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [incoming, incomingCode, hi]
  · simp [incoming, incomingCode, hi]
    omega

theorem incoming_injective : Function.Injective incoming := by
  intro i j h
  apply Fin.ext
  have hc := congrArg incomingCode h
  simpa only [incomingCode_incoming] using hc

end Tile.Construction.Passes.Delay.WestReceivers



end

-- source: Tile.Construction.Passes.Delay.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralRouteRoles

theorem delayFamily_fibre_union (e : Direction 3)
    (p : GluePort Tile.Construction.Passes.Delay.Core.Label) :
    delayFamily.fibre e p =
      stationFamily.fibre e p ∪ routeFamily.fibre e p := by
  simp only [delayFamily, Tile.Construction.Family.Family.fibre_union]

end Tile.Construction.Passes.Delay.Inventory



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

theorem toward_shiftX (d : Int) (a b : Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward (shiftX d a) (shiftX d b) =
      Tile.Construction.Passes.Fan.StructuralGuide.toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.toward, shiftX, hp, hm]
  rfl

theorem serialTile_shiftX (d : Int) (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile (xs.map (shiftX d)) (shiftX d producer) incoming edge finalPort
      ⟨i.val, by simpa using i.isLt⟩ =
    serialTile xs producer incoming edge finalPort i := by
  have hp (j : Fin xs.length) :
      point (xs.map (shiftX d)) ⟨j.val, by simpa using j.isLt⟩ =
        shiftX d (point xs j) := by simp [point]
  have hprior :
      prior (xs.map (shiftX d)) (shiftX d producer)
        ⟨i.val, by simpa using i.isLt⟩ = shiftX d (prior xs producer i) := by
    unfold prior
    split_ifs <;> simp [point]
  funext e
  simp only [serialTile, List.length_map, hp, hprior, toward_shiftX]
  split_ifs <;> simp only [point, List.getElem_map, toward_shiftX]
  rfl

theorem serialTile_cast (xs ys : List Pt) (h : xs = ys) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i =
    serialTile ys producer incoming edge finalPort
      ⟨i.val, by simpa only [← h] using i.isLt⟩ := by
  subst ys
  rfl

/-- A lower-route tile depends on the semantic path index, never its column. -/
theorem lowerTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) (i : Fin (lowerPoints x 0 first).length) :
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first x 0 i =
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first 31 0
      ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩ := by
  have hp := lowerPoints_shiftX first 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (lowerPoints x 0 first) (x,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩)) i = _
  have h := serialTile_shiftX (x - 31) (lowerPoints 31 0 first) (31,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩))
    ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

theorem shiftX_injective (d : Int) : Function.Injective (shiftX d) := by
  intro a b h
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, byCoord, bz⟩
  simp only [shiftX, Prod.mk.injEq] at h ⊢
  omega

theorem cleanAfter_shiftX (d : Int) (previous : Pt) (xs : List Pt) :
    cleanAfter (shiftX d previous) (xs.map (shiftX d)) =
      (cleanAfter previous xs).map (shiftX d) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons q rest ih =>
      by_cases h : q = previous
      · subst q
        simp [cleanAfter, ih]
      · have h' : shiftX d q ≠ shiftX d previous :=
          fun eq => h ((shiftX_injective d) eq)
        simp [cleanAfter, h, h', ih]

theorem cleanCorners_shiftX (d : Int) (xs : List Pt) :
    cleanCorners (xs.map (shiftX d)) =
      (cleanCorners xs).map (shiftX d) := by
  cases xs with
  | nil => rfl
  | cons q rest => simp [cleanCorners, cleanAfter_shiftX]

theorem tailPoints_shiftX (x d : Int) (fromZ1 : Bool) :
    tailPoints (x + d) 0 fromZ1 =
      (tailPoints x 0 fromZ1).map (shiftX d) := by
  have hc :
      ([(x+d,2,if fromZ1 then 1 else 0), (x+d,2,5),
        (x+d+1,2,5), (x+d+1,8,5)] : List Pt) =
      ([(x,2,if fromZ1 then 1 else 0), (x,2,5),
        (x+1,2,5), (x+1,8,5)] : List Pt).map (shiftX d) := by
    cases fromZ1 <;> simp [shiftX, add_assoc, add_comm, add_left_comm]
  unfold tailPoints
  simp only [zero_add]
  rw [hc, polyline_shiftX]

theorem excursionCorners_shiftX (x d v : Int)
    (bit first final : Bool) :
    excursionCorners (x + d) 0 v bit first final =
      (excursionCorners x 0 v bit first final).map (shiftX d) := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners, shiftX, add_assoc, add_comm, add_left_comm] <;>
    omega

theorem excursionPoints_shiftX (x d : Int) (phase : Nat)
    (bit first final : Bool) :
    excursionPoints (x + d) 0 phase bit first final =
      (excursionPoints x 0 phase bit first final).map (shiftX d) := by
  unfold excursionPoints
  rw [excursionCorners_shiftX, cleanCorners_shiftX, polyline_shiftX]

theorem prefixPoints_shiftX (x d : Int) (k : DKey) :
    prefixPoints (x + d) 0 k =
      (prefixPoints x 0 k).map (shiftX d) := by
  cases k with
  | idle phase => simpa [prefixPoints] using tailPoints_shiftX x d false
  | deposit phase bit first final =>
      cases final <;>
        simp [prefixPoints, excursionPoints_shiftX, tailPoints_shiftX,
          List.map_append, List.map_drop]
  | dormant => rfl

theorem prefixPoints_length (x : Int) (k : DKey) :
    (prefixPoints x 0 k).length = (prefixPoints 31 0 k).length := by
  have h := congrArg List.length (prefixPoints_shiftX 31 (x - 31) k)
  simpa using h

theorem prefixTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) (i : Fin (prefixPoints x 0 k).length) :
    prefixTile μ p k x 0 i =
      prefixTile μ p k 31 0
        ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩ := by
  have hp := prefixPoints_shiftX 31 (x - 31) k
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (prefixPoints x 0 k) (x,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k) i = _
  have h := serialTile_shiftX (x - 31) (prefixPoints 31 0 k) (31,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k)
    ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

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

-- source: Tile.Construction.Passes.Delay.SerialClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Every present serial face is its incoming label, an indexed internal
output, or the declared final output. This holds even before proving that
input and output directions differ. -/
theorem serialTile_face_cases (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label))
    (i : Fin xs.length) (e : Direction 3) (g : Label)
    (hf : serialTile xs producer incoming edge finalPort i e = some g) :
    (e = toward (point xs i) (prior xs producer i) ∧
      (if i.val = 0 then incoming else edge (i.val-1)) = g) ∨
    (∃ h : i.val+1 < xs.length,
      e = toward (point xs i) (point xs ⟨i.val+1,h⟩) ∧ edge i.val = g) ∨
    (¬i.val+1 < xs.length ∧ finalPort = some (e,g)) := by
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · left
    refine ⟨he,?_⟩
    simpa only [serialTile,he,↓reduceIte,Option.some.injEq] using hf
  · simp only [serialTile,he,↓reduceIte] at hf
    by_cases hn : i.val+1 < xs.length
    · simp only [hn,dite_true] at hf
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val+1,hn⟩)
      · right; left
        refine ⟨hn,hd,?_⟩
        simpa only [hd,↓reduceIte,Option.some.injEq] using hf
      · simp only [hd,↓reduceIte] at hf
        contradiction
    · simp only [hn,dite_false] at hf
      cases hfinal : finalPort with
      | none => simp only [hfinal] at hf; contradiction
      | some pair =>
        obtain ⟨d,l⟩ := pair
        by_cases hd : e = d
        · right; right
          refine ⟨hn,?_⟩
          have hg : l = g := by simpa only [hfinal,hd,↓reduceIte,Option.some.injEq] using hf
          simpa only [hd,hg] using hfinal
        · simp only [hfinal,hd,↓reduceIte] at hf
          contradiction

/-- The incoming face is always the source incoming label at zero, and
otherwise the immediately preceding indexed edge. -/
theorem serialTile_incoming_face (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (prior xs producer i)) =
      some (if i.val = 0 then incoming else edge (i.val-1)) := by
  simp [serialTile]

/-- With distinct ports, the internal output agrees with the source
constructor's outgoing assignment. -/
theorem serialTile_internal_out (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : i.val+1 < xs.length)
    (hno : toward (point xs i) (prior xs producer i) ≠
      toward (point xs i) (point xs ⟨i.val+1,hn⟩)) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (point xs ⟨i.val+1,hn⟩)) = some (edge i.val) := by
  simp [serialTile,hn,hno.symm]

/-- The final outgoing assignment is unmasked when its face differs from
incoming. This is the terminal source-fidelity condition. -/
theorem serialTile_final_out (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : ¬i.val+1 < xs.length) (d : Direction 3) (g : Label)
    (hfinal : finalPort = some (d,g))
    (hno : toward (point xs i) (prior xs producer i) ≠ d) :
    serialTile xs producer incoming edge finalPort i d = some g := by
  simp [serialTile,hn,hfinal,hno.symm]

end Tile.Construction.Passes.Delay.SerialClassifier



end

-- source: Tile.Construction.Passes.Delay.SegmentGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

/-- Incoming and outgoing ports never coincide, including the entry and west boundary. -/
theorem lower_ports_distinct (first : Bool) :
    ∀ i, lowerIncoming first i ≠ lowerOutgoing first i := by
  cases first <;> decide

/-- Every internal edge is a unit lattice move with opposite receiver face. -/
theorem lower_internal_geometry (first : Bool) :
    ∀ i : Fin (lowerPoints 31 0 first).length,
      ∀ h : i.val+1 < (lowerPoints 31 0 first).length,
        nbr (lowerPosition first i) (lowerOutgoing first i) =
          lowerPosition first ⟨i.val+1,h⟩ ∧
        lowerIncoming first ⟨i.val+1,h⟩ = (lowerOutgoing first i).opposite := by
  cases first <;> decide

theorem segmentPiece_positions (μ : Mode) (p : Parity) (k : DKey) (first : Bool) :
    (segmentPiece μ p k first 31 0).map Prod.fst = segmentPositions first := by
  simp [segmentPiece,lowerPiece,westPiece,segmentPositions,lowerPosition,
    List.map_map,Function.comp_def]

/-- The complete segment plus either selected next-piece entry has no repeated site. -/
theorem segment_exit_nodup (first final : Bool) :
    (segmentPositions first ++ [if final then pos (-1) 8 6 else pos (-1) 8 4]).Nodup := by
  cases first <;> cases final <;> decide

end Tile.Construction.Passes.Delay.SegmentGeometry



end

-- source: Tile.Construction.Passes.Delay.StationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

@[simp] theorem north_ne_forbidden (μ : Mode) (port : NorthPort) (w : ForbiddenLabel) :
    Label.north μ port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem guide_ne_forbidden (μ : Mode) (p : Parity) (s : DState)
    (port : GuidePort) (w : ForbiddenLabel) :
    Label.guide μ p s port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem reset_ne_forbidden (μ : Mode) (p : Parity) (k : ResetToken)
    (w : ForbiddenLabel) :
    Label.resetStart μ p k ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

theorem noForbidden_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : ∀ w, g₁ ≠ forbiddenLabel w) (h₂ : ∀ w, g₂ ≠ forbiddenLabel w) :
    NoForbidden (tile2 d₁ g₁ d₂ g₂) := by
  intro e w
  simp only [tile2]
  split_ifs <;> simp_all

theorem noForbidden_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) (μ : Mode) :
    NoForbidden (tile2 d₁ (.north μ g₁) d₂ (.north μ g₂)) := by
  apply noForbidden_tile2
  · intro w; simp
  · intro w; simp

theorem noForbidden_readerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (r : Tile.Construction.Passes.Delay.Reader.Role) : NoForbidden (readerTile μ p s b r) := by
  intro e w
  cases r <;> simp [readerTile] <;> try split_ifs <;> simp_all

theorem noForbidden_readerPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ readerPiece μ p s b) : NoForbidden x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noForbidden_readerTile μ p s b r

theorem noForbidden_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoForbidden (guideTile μ p s i) := by
  intro e w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noForbidden_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ guidePiece μ p s) : NoForbidden x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noForbidden_guideTile μ p s i

theorem noForbidden_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startTile μ p s b) := by
  cases p <;> exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startSecondTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (bridgeStartTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (northCornerTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoForbidden (northRunTile μ p s b i) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoForbidden x.2 := by
  cases p
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_bridgeStartTile,
      noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .even s b i
    · exact noForbidden_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_startSecondTile,
      noForbidden_bridgeStartTile, noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .odd s b i
    · exact noForbidden_oddTerminal μ .odd s b (a, t) h

theorem noForbidden_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) :
    NoForbidden (changedStoreTile μ p s b q t) := by
  intro e w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoForbidden t := noForbidden_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_north_tile2 _ _ _ _ μ
    · simpa only [hbridge] using noForbidden_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noForbidden_changedStoreTile μ p s b q t ht

theorem noForbidden_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (returnTile μ p s b i) := by
  intro e w
  simp only [returnTile]
  split_ifs <;> simp

theorem noForbidden_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (changedReturnTile μ p s b i) := by
  intro e w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noForbidden_returnTile μ p s b i e w

theorem noForbidden_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) : NoForbidden (changedLoTile μ p s b q t) := by
  intro e w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_changedReturnTile μ p s b i
    · exact noForbidden_north_tile2 _ _ _ _ μ
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noForbidden_changedReturnTile μ p s b i

theorem noForbidden_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noForbidden_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoForbidden t := by
      cases p
      · exact noForbidden_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noForbidden_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noForbidden_changedLoTile μ p s b q t ht

theorem noForbidden_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (forkTile μ p s b) := by
  intro e w
  simp only [forkTile]
  split_ifs <;> simp_all

theorem noForbidden_nativeStationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ nativeStationPiece μ p s b) : NoForbidden x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  · rcases List.mem_append.mp hfront with hreader | hstore
    · exact noForbidden_readerPiece μ p s b x hreader
    · exact noForbidden_nativeStorePiece μ p s b x hstore
  · exact noForbidden_nativeReturnPiece μ p s b x hreturn

theorem noForbidden_stationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ p s b) : NoForbidden x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact noForbidden_nativeStationPiece μ p s b x hnative
    · exact noForbidden_guidePiece μ p (delta s b).2 x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noForbidden_forkTile μ p s b

theorem stationFamily_noForbidden (e : Direction 3)
    (w : ForbiddenLabel)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (forbiddenLabel w) := by
  obtain ⟨μ,p,s,b,q,hmem⟩ := (mem_stationFamily_stock_iff t).mp ht
  exact noForbidden_stationPiece μ p s b (q,t) hmem e w

end Tile.Construction.Passes.Delay.StationExclusion



end

-- source: Tile.Construction.Passes.Delay.Receivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralWestExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

theorem stationFamily_noWest (e : Direction 3)
    (w : Tile.Construction.Passes.Delay.West.WestLabel)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (.west w) := by
  exact Tile.Construction.Passes.Delay.StationExclusion.stationFamily_noForbidden e (.west w) t ht

/-- Route labels occur only in reset-route tiles, never in a station tile. -/
theorem stationFamily_noRoute (e : Direction 3) (μ : Mode) (p : Parity)
    (k : DKey) (port : RoutePort) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (.route μ p k port) := by
  exact Tile.Construction.Passes.Delay.StationExclusion.stationFamily_noForbidden e
      (.route μ p k port) t ht

end Tile.Construction.Passes.Delay.StructuralWestExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralWestJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.West

open Tile.Construction.Passes.Delay.WestReceivers

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

open Tile.Construction.Passes.Delay.Inventory

theorem incoming_ne_arrive (i : Fin 30) : incoming i ≠ .arrive := by
  intro h
  have hc : i.val = 30 := by
    calc
      i.val = incomingCode (incoming i) := (incomingCode_incoming i).symm
      _ = incomingCode .arrive := congrArg incomingCode h
      _ = 30 := rfl
  exact (Nat.ne_of_lt i.isLt) hc

theorem role_receiver_west_or_middle (μ μ' : Mode) (p p' : Parity)
    (k k' : DKey) (port : WestPort) (r : Role k')
    (hface : roleTile μ' p' k' r xp =
      some (.west (label μ p k port))) :
    (∃ (h : continuing k' = true) (j : Fin 30), r = .west h j) ∨
      (∃ h : continuing k' = true, r = .middleFork h) := by
  cases r with
  | west h j => exact Or.inl ⟨h,j,rfl⟩
  | «prefix» j =>
      have h := serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
        (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k')
        (prefixFinal μ' p' k') j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; cases k' <;> simp [prefixEdge])
        (by
          intro d l hf hd
          cases k' with
          | idle phase =>
              simp [prefixFinal] at hf
              cases hf
              subst l
              simp
          | deposit phase bit first final =>
              cases final <;> simp [prefixFinal] at hf <;>
                cases hf <;> subst l <;> simp
          | dormant => simp [prefixFinal] at hf)
      exact False.elim (h hface)
  | tailFork h => simp [roleTile, tailForkTile, xp, xm, zm, zp] at hface
  | lowerFirst h j =>
      have hn := serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
        (.route μ' p' k' (.lowerStart true))
        (fun n => .route μ' p' k' (.lowerEdge true n))
        (some (xm, .west (label μ' p' k' .entrance))) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
      exact False.elim (hn hface)
  | lowerMiddle h j =>
      have hn := serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
        (.route μ' p' k' (.lowerStart false))
        (fun n => .route μ' p' k' (.lowerEdge false n))
        (some (xm, .west (label μ' p' k' .entrance))) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
      exact False.elim (hn hface)
  | middleFork h => exact Or.inr ⟨h,rfl⟩
  | head h j =>
      have hn := serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
        (.route μ' p' k' .upperStart)
        (fun n => .route μ' p' k' (.headEdge n))
        (some (zp, nextLaunch μ' p' k')) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,zp] using hd))
      exact False.elim (hn hface)

theorem role_receiver_west (μ μ' : Mode) (p p' : Parity)
    (k k' : DKey) (i : Fin 30) (r : Role k')
    (hface : roleTile μ' p' k' r xp =
      some (.west (label μ p k (incoming i)))) :
    ∃ (h : continuing k' = true) (j : Fin 30), r = .west h j := by
  obtain hwest | ⟨h,hr⟩ := role_receiver_west_or_middle μ μ' p p' k k' (incoming i) r hface
  · exact hwest
  · subst r
    simp [roleTile,middleForkTile,xp,xm,zm,zp] at hface
    have hp : incoming i = .arrive := (congrArg WestLabel.port hface).symm
    exact False.elim (incoming_ne_arrive i hp)

theorem routeFamily_west_fibre (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 30) (hs : continuing (keyOf s) = true) :
    routeFamily.fibre xp
        (some (.west (label μ p (keyOf s) (incoming i)))) =
      {Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s) i} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨⟨⟨μ',p',s'⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile μ' p' (keyOf s'.val) r = t at hr
    rw [← hr] at hface ⊢
    obtain ⟨h,j,hrole⟩ := role_receiver_west μ μ' p p'
      (keyOf s) (keyOf s'.val) i r hface
    subst r
    have hwest : label μ' p' (keyOf s'.val) (incoming j) =
        label μ p (keyOf s) (incoming i) := by
      simpa only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile,
        (west_faces μ' p' (keyOf s'.val) j).1, Option.map_some,
        Option.some.injEq, Tile.Construction.Passes.Delay.Core.Label.west.injEq] using hface
    have hμ : μ' = μ := congrArg WestLabel.mode hwest
    have hp : p' = p := congrArg WestLabel.parity hwest
    have hk : keyOf s'.val = keyOf s := congrArg WestLabel.key hwest
    have hj : j = i := incoming_injective (congrArg WestLabel.port hwest)
    subst μ'; subst p'; subst j
    change Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s'.val)
        i ∈
      {Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s) i}
    simp [hk]
  · intro ht
    have ht' : t = Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s)
        i := by
      simpa using ht
    subst t
    have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [continuing, DKey.live]
    exact ⟨Tile.Construction.Family.Family.gen_mem_stock routeFamily
      (⟨(μ,p,⟨s,hlive⟩),.west hs i⟩),
      by simp only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile,
        (west_faces μ p (keyOf s) i).1, Option.map_some]⟩

theorem delayFamily_west_fibre (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 30) (hs : continuing (keyOf s) = true) :
    delayFamily.fibre xp
        (some (.west (label μ p (keyOf s) (incoming i)))) =
      {Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s) i} := by
  have hstation : stationFamily.fibre xp
      (some (.west (label μ p (keyOf s) (incoming i)))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨hstock,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    exact stationFamily_noWest xp (label μ p (keyOf s) (incoming i)) t hstock hface
  rw [delayFamily_fibre_union, hstation,
    routeFamily_west_fibre μ p s i hs]
  simp

end Tile.Construction.Passes.Delay.StructuralWestJoint



end

-- source: Tile.Construction.Passes.Delay.SegmentReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.SegmentGeometry

/-- An indexed lower label occurs only as the preceding input or current
output of the same keyed lower path. The statement covers both lower shapes. -/
theorem lowerEdge_face_source (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (i : Nat)
    (j : Fin (lowerPoints 31 0 first').length) (e : Direction 3)
    (hf : lowerTile μ' p' k' first' 31 0 j e =
      some (.route μ p k (.lowerEdge first i))) :
    μ' = μ ∧ p' = p ∧ k' = k ∧ first' = first ∧
      ((0 < j.val ∧ j.val-1 = i ∧ e = lowerIncoming first' j) ∨
       (j.val+1 < (lowerPoints 31 0 first').length ∧ j.val = i ∧
        e = lowerOutgoing first' j)) := by
  obtain hin | hout | hfinal := serialTile_face_cases
    (lowerPoints 31 0 first') (31,8,5)
    (.route μ' p' k' (.lowerStart first'))
    (fun n => .route μ' p' k' (.lowerEdge first' n))
    (some (xm, .west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j e
    (.route μ p k (.lowerEdge first i)) hf
  · obtain ⟨he,hg⟩ := hin
    by_cases hz : j.val = 0
    · simp [hz] at hg
    · simp only [hz,↓reduceIte,Label.route.injEq,RoutePort.lowerEdge.injEq] at hg
      obtain ⟨hμ,hp,hk,hfirst,hi⟩ := hg
      exact ⟨hμ,hp,hk,hfirst,Or.inl ⟨by omega,hi,he⟩⟩
  · obtain ⟨hn,he,hg⟩ := hout
    simp only [Label.route.injEq,RoutePort.lowerEdge.injEq] at hg
    obtain ⟨hμ,hp,hk,hfirst,hi⟩ := hg
    exact ⟨hμ,hp,hk,hfirst,Or.inr ⟨hn,hi,by simpa [lowerOutgoing,hn] using he⟩⟩
  · simp at hfinal

/-- At the receiving face of an internal edge, the emitting source index
is impossible; the source tile must be the next cell of this exact path. -/
theorem lowerEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length)
    (j : Fin (lowerPoints 31 0 first').length)
    (hf : lowerTile μ' p' k' first' 31 0 j (lowerOutgoing first i).opposite =
      some (.route μ p k (.lowerEdge first i.val))) :
    lowerTile μ' p' k' first' 31 0 j =
      lowerTile μ p k first 31 0 ⟨i.val+1,hi⟩ := by
  obtain ⟨hμ,hp,hk,hfirst,hin | hout⟩ :=
    lowerEdge_face_source μ μ' p p' k k' first first' i.val j _ hf
  · subst μ'; subst p'; subst k'; subst first'
    have hj : j = ⟨i.val+1,hi⟩ := by
      apply Fin.ext
      change j.val = i.val+1
      omega
    subst j
    rfl
  · subst μ'; subst p'; subst k'; subst first'
    have hj : j = i := Fin.ext hout.2.1
    subst j
    exact False.elim (Direction.opposite_ne_self _ hout.2.2)

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- All other route roles are excluded by source label constructors. -/
theorem role_lowerEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length) (r : Role k')
    (hf : roleTile μ' p' k' r (lowerOutgoing first i).opposite =
      some (.route μ p k (.lowerEdge first i.val))) :
    roleTile μ' p' k' r = lowerTile μ p k first 31 0 ⟨i.val+1,hi⟩ := by
  cases r with
  | lowerFirst h j => exact lowerEdge_receiver_eq μ μ' p p' k k' first true i hi j hf
  | lowerMiddle h j => exact lowerEdge_receiver_eq μ μ' p p' k k' first false i hi j hf
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k')
      (prefixFinal μ' p' k') j (.route μ p k (.lowerEdge first i.val))
      (lowerOutgoing first i).opposite (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle phase => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit phase bit initial final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | tailFork h =>
    simp only [roleTile,tailForkTile] at hf
    split_ifs at hf <;> simp_all
  | middleFork h =>
    simp only [roleTile,middleForkTile] at hf
    split_ifs at hf <;> simp_all
  | west h j =>
    simp only [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile] at hf
    split_ifs at hf <;> simp_all
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (.route μ p k (.lowerEdge first i.val))
      (lowerOutgoing first i).opposite (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd
    cases hfinal
    simp [nextLaunch]

/-- Lift source-role uniqueness and station exclusion to the joint family.
The positive member must be an actual route-family tile, not an arbitrary key. -/
theorem delayFamily_fibre_singleton (e : Direction 3) (g : Label)
    (target : PhysicalTile 3 Label)
    (hstation : ∀ t ∈ stationFamily.stock, t e ≠ some g)
    (hrole : ∀ (μ : Mode) (p : Parity) (k : DKey) (r : Role k),
      roleTile μ p k r e = some g → roleTile μ p k r = target)
    (hmem : target ∈ routeFamily.stock) (hface : target e = some g) :
    delayFamily.fibre e (some g) = {target} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    rw [mem_delayFamily_stock_iff] at ht
    rcases ht with ht | ht
    · exact False.elim (hstation t ht hf)
    · obtain ⟨⟨⟨μ,p,s⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile μ p (keyOf s.val) r = t at hr
      rw [← hr] at hf ⊢
      simpa only [Finset.mem_singleton] using hrole μ p (keyOf s.val) r hf
  · intro ht
    have heq : t = target := by simpa using ht
    subst t
    exact ⟨(mem_delayFamily_stock_iff _).mpr (Or.inr hmem),hface⟩

/-- The entire operational family has exactly the next source lower tile
at an internal receiving face; station exclusion is consumed here. -/
theorem delayFamily_lowerEdge_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length) :
    delayFamily.fibre (lowerOutgoing first i).opposite
      (some (.route μ p (keyOf s) (.lowerEdge first i.val))) =
      {lowerTile μ p (keyOf s) first 31 0 ⟨i.val+1,hi⟩} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute _ μ p (keyOf s) (.lowerEdge first i.val) t ht
  · intro μ' p' k' r hf
    exact role_lowerEdge_receiver_eq μ μ' p p' (keyOf s) k' first i hi r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    cases first
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerMiddle hs ⟨i.val+1,hi⟩⟩
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerFirst hs ⟨i.val+1,hi⟩⟩
  · rw [← (lower_internal_geometry first i hi).2]
    simpa [lowerTile,lowerIncoming,Tile.Construction.Passes.Delay.West.label] using
        serialTile_incoming_face
      (lowerPoints 31 0 first) (31,8,5)
      (.route μ p (keyOf s) (.lowerStart first))
      (fun n => .route μ p (keyOf s) (.lowerEdge first n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .entrance)))
          ⟨i.val+1,hi⟩

/-- The last west tile is received by the keyed middle fork. The generic
west classifier simultaneously excludes every serial source role. -/
theorem delayFamily_west_arrive_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    delayFamily.fibre xp
      (some (.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive))) =
      {middleForkTile μ p (keyOf s)} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noWest xp _ t ht
  · intro μ' p' k' r hf
    obtain ⟨h,j,hr⟩ | ⟨h,hr⟩ :=
      Tile.Construction.Passes.Delay.StructuralWestJoint.role_receiver_west_or_middle μ μ' p p'
          (keyOf s) k' .arrive r hf
    · subst r
      have hw : Tile.Construction.Passes.Delay.West.label μ' p' k'
          (Tile.Construction.Passes.Delay.West.incoming j) =
          Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive := by
        simpa only [roleTile,westTile,(Tile.Construction.Passes.Delay.West.west_faces μ' p' k' j).1,
          Option.map_some,Option.some.injEq,Label.west.injEq] using hf
      exact False.elim (Tile.Construction.Passes.Delay.StructuralWestJoint.incoming_ne_arrive j
        (congrArg Tile.Construction.Passes.Delay.West.WestLabel.port hw))
    · subst r
      have hw : Tile.Construction.Passes.Delay.West.label μ' p' k' .arrive =
          Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive := by
        simpa [roleTile,middleForkTile,xp,xm,zm,zp,Tile.Construction.Passes.Delay.West.label] using
            hf
      have hμ : μ' = μ := congrArg Tile.Construction.Passes.Delay.West.WestLabel.mode hw
      have hp : p' = p := congrArg Tile.Construction.Passes.Delay.West.WestLabel.parity hw
      have hk : k' = keyOf s := congrArg Tile.Construction.Passes.Delay.West.WestLabel.key hw
      subst μ'; subst p'
      simpa only [roleTile,hk]
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily ⟨(μ,p,⟨s,hlive⟩),.middleFork hs⟩
  · simp [middleForkTile,xp,xm,zm,zp,Tile.Construction.Passes.Delay.West.label]

end Tile.Construction.Passes.Delay.SegmentReceivers



end

-- source: Tile.Construction.Passes.Delay.SegmentRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.Inventory

/-- The source no-reversal certificate ensures the outgoing assignment is
not masked by the serial constructor's incoming-face test. -/
theorem lower_output_face (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length) :
    (lowerMove μ p k first i).2 (lowerOutgoing first i) =
      some (.route μ p k (.lowerEdge first i.val)) := by
  simp only [lowerMove,lowerTile,lowerOutgoing,hi,dite_true]
  apply Tile.Construction.Passes.Delay.SerialClassifier.serialTile_internal_out
  simpa [lowerIncoming,lowerOutgoing,hi] using lower_ports_distinct first i

/-- The final source edge to the west chain is also free of input clobber. -/
theorem lower_final_output (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length)
    (hi : ¬i.val+1 < (lowerPoints 31 0 first).length) :
    (lowerMove μ p k first i).2 xm =
      some (.west (Tile.Construction.Passes.Delay.West.label μ p k .entrance)) := by
  simp only [lowerMove,lowerTile,Tile.Construction.Passes.Delay.West.label]
  apply Tile.Construction.Passes.Delay.SerialClassifier.serialTile_final_out _ _ _ _ _ i hi xm _ rfl
  simpa [lowerIncoming,lowerOutgoing,hi] using lower_ports_distinct first i

theorem lower_other_empty (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) (e : Direction 3)
    (hin : e ≠ lowerIncoming first i) (hout : e ≠ lowerOutgoing first i) :
    (lowerMove μ p k first i).2 e = none := by
  simp only [lowerIncoming] at hin
  by_cases hi : i.val+1 < (lowerPoints 31 0 first).length
  · simp only [lowerOutgoing,hi,dite_true] at hout
    simp [lowerMove,lowerTile,serialTile,hi,hin,hout]
  · simp only [lowerOutgoing,hi,dite_false] at hout
    simp [lowerMove,lowerTile,serialTile,hi,hin,hout]

end Tile.Construction.Passes.Delay.SegmentRoute



end

-- source: Tile.Construction.Passes.Delay.SegmentStarts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentStarts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- A glue excluded from every internal and final output can occur only
at serial index zero, as the declared incoming label. -/
theorem serial_start_source (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt) (incoming : Label)
    (edge : Nat → Label) (finalPort : Option (Direction 3 × Label))
    (j : Fin xs.length) (e : Direction 3) (g : Label)
    (hedge : ∀ n, edge n ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g)
    (hf : serialTile xs producer incoming edge finalPort j e = some g) :
    j.val = 0 ∧ incoming = g := by
  obtain ⟨he,hg⟩ | ⟨hn,he,hg⟩ | ⟨hn,hg⟩ :=
    serialTile_face_cases xs producer incoming edge finalPort j e g hf
  · by_cases hz : j.val = 0
    · exact ⟨hz,by simpa only [hz,↓reduceIte] using hg⟩
    · exact False.elim (hedge _ (by simpa only [hz,↓reduceIte] using hg))
  · exact False.elim (hedge _ hg)
  · exact False.elim (hfinal e g hg rfl)

theorem lowerStart_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (j : Fin (lowerPoints 31 0 first').length)
    (hf : lowerTile μ' p' k' first' 31 0 j zp =
      some (.route μ p k (.lowerStart first))) :
    lowerTile μ' p' k' first' 31 0 j = lowerTile μ p k first 31 0 (lowerZero first) := by
  obtain ⟨hj,hg⟩ := serial_start_source (lowerPoints 31 0 first') (31,8,5)
    (.route μ' p' k' (.lowerStart first'))
    (fun n => .route μ' p' k' (.lowerEdge first' n))
    (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j zp
    (.route μ p k (.lowerStart first)) (by intro n; simp)
    (by intro d l h; cases h; simp) hf
  simp only [Label.route.injEq,RoutePort.lowerStart.injEq] at hg
  obtain ⟨hμ,hp,hk,hfirst⟩ := hg
  subst μ'; subst p'; subst k'; subst first'
  have hidx : j = lowerZero first := Fin.ext hj
  subst j
  rfl

/-- Only the lower source's zero index receives a lowerStart glue on zp. -/
theorem role_lowerStart_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first : Bool) (r : Role k')
    (hf : roleTile μ' p' k' r zp = some (.route μ p k (.lowerStart first))) :
    roleTile μ' p' k' r = lowerTile μ p k first 31 0 (lowerZero first) := by
  cases r with
  | lowerFirst h j => exact lowerStart_receiver_eq μ μ' p p' k k' first true j hf
  | lowerMiddle h j => exact lowerStart_receiver_eq μ μ' p p' k k' first false j hf
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k') (prefixFinal μ' p' k') j
      (.route μ p k (.lowerStart first)) zp (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle phase => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit phase bit initial final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | tailFork h => simp [roleTile,tailForkTile,zp,xp,zm] at hf
  | middleFork h => simp [roleTile,middleForkTile,zp,xp,zm] at hf
  | west h j => simp [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile,zp,xp,xm] at hf
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (.route μ p k (.lowerStart first)) zp
      (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd
    cases hfinal
    simp [nextLaunch]

theorem delayFamily_lowerStart_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (first : Bool) :
    delayFamily.fibre zp (some (.route μ p (keyOf s) (.lowerStart first))) =
      {lowerTile μ p (keyOf s) first 31 0 (lowerZero first)} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute zp μ p (keyOf s) (.lowerStart first) t ht
  · intro μ' p' k' r hf
    exact role_lowerStart_receiver_eq μ μ' p p' (keyOf s) k' first r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    cases first
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerMiddle hs (lowerZero false)⟩
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerFirst hs (lowerZero true)⟩
  · have hin : lowerIncoming first (lowerZero first) = zp := by cases first <;> decide
    rw [← hin]
    simpa [lowerTile,lowerIncoming,lowerZero,Tile.Construction.Passes.Delay.West.label] using
      serialTile_incoming_face (lowerPoints 31 0 first) (31,8,5)
        (.route μ p (keyOf s) (.lowerStart first))
        (fun n => .route μ p (keyOf s) (.lowerEdge first n))
        (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .entrance)))
            (lowerZero first)

/-- Both lower shapes exclude the upper-start glue by keyed port tags. -/
theorem lower_ne_upperStart (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first : Bool) (j : Fin (lowerPoints 31 0 first).length) :
    lowerTile μ' p' k' first 31 0 j zm ≠ some (.route μ p k .upperStart) := by
  apply serialTile_ne_face (lowerPoints 31 0 first) (31,8,5)
    (.route μ' p' k' (.lowerStart first))
    (fun n => .route μ' p' k' (.lowerEdge first n))
    (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
    (.route μ p k .upperStart) zm (by simp) (by intro n; simp)
  intro d l h hd
  cases h
  simp

/-- Only head zero receives the final fork's upper-start glue on zm. -/
theorem role_upperStart_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (r : Role k')
    (hf : roleTile μ' p' k' r zm = some (.route μ p k .upperStart)) :
    roleTile μ' p' k' r = headTile μ p k (nextLaunch μ p k) (-1) 0 headZero := by
  cases r with
  | lowerFirst h j => exact False.elim (lower_ne_upperStart μ μ' p p' k k' true j hf)
  | lowerMiddle h j => exact False.elim (lower_ne_upperStart μ μ' p p' k k' false j hf)
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k') (prefixFinal μ' p' k') j
      (.route μ p k .upperStart) zm (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle phase => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit phase bit initial final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | tailFork h => simp [roleTile,tailForkTile,zp,xp,zm] at hf
  | middleFork h => simp [roleTile,middleForkTile,zp,xp,zm] at hf
  | west h j => simp [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile,zm,xp,xm] at hf
  | head h j =>
    obtain ⟨hj,hg⟩ := serial_start_source (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j zm (.route μ p k .upperStart)
      (by intro n; simp) (by intro d l h; cases h; simp [nextLaunch]) hf
    simp only [Label.route.injEq] at hg
    obtain ⟨hμ,hp,hk,hport⟩ := hg
    subst μ'; subst p'; subst k'
    have hidx : j = headZero := Fin.ext hj
    subst j
    rfl

theorem delayFamily_upperStart_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    delayFamily.fibre zm (some (.route μ p (keyOf s) .upperStart)) =
      {headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 headZero} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute zm μ p (keyOf s) .upperStart t ht
  · intro μ' p' k' r hf
    exact role_upperStart_receiver_eq μ μ' p p' (keyOf s) k' r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.head hs headZero⟩
  · have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point (headPoints (-1) 0) headZero)
        (prior (headPoints (-1) 0) (-1,8,5) headZero) = zm := by decide
    rw [← hin]
    simpa [headTile,headZero] using serialTile_incoming_face
      (headPoints (-1) 0) (-1,8,5) (.route μ p (keyOf s) .upperStart)
      (fun n => .route μ p (keyOf s) (.headEdge n))
      (some (zp,nextLaunch μ p (keyOf s))) headZero

end Tile.Construction.Passes.Delay.SegmentStarts



end

-- source: Tile.Construction.Passes.Delay.StageGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

end Tile.Construction.Passes.Delay.Control

namespace Tile.Construction.Passes.Delay.StageGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Positions

theorem prefixPiece_positions (μ : Mode) (p : Parity) (k : DKey) :
    (prefixPiece μ p k 31 0).map Prod.fst = serialPrefixPositions k := by
  simp [prefixPiece,serialPrefixPositions,pointPosition,List.map_map,Function.comp_def]

theorem headPiece_positions (μ : Mode) (p : Parity) (k : DKey)
    (next : Tile.Construction.Passes.Delay.Core.Label) :
    (headPiece μ p k next (-1) 0).map Prod.fst = headGeom := by
  simp [headPiece,headGeom,pointPosition,List.map_map,Function.comp_def]

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.SegmentIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute

open Tile.Construction.Passes.Delay.SegmentStarts

theorem sourceMoves_length (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    (sourceMoves μ p s first final).length = 79 := by
  simp [sourceMoves,segmentPiece,lowerPiece,westPiece,lower_length]

/-- The induction enumerates precisely the source list, including its exit. -/
theorem sourceMoves_eq_range (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    sourceMoves μ p s first final = (List.range 79).map (sourceMove μ p s first final) := by
  apply List.ext_getElem
  · simp [sourceMoves_length]
  · intro n hn hm
    simp only [List.getElem_map,List.getElem_range]
    simp [sourceMove,List.getElem?_eq_getElem,hn]

theorem map_getD {α β : Type*} (f : α → β) (xs : List α) (n : Nat) (d : α) :
    f ((xs[n]?).getD d) = (((xs.map f)[n]?).getD (f d)) := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

theorem sourceMove_position (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) :
    (sourceMove μ p s first final n).1 = segmentPosition first final n := by
  unfold sourceMove
  rw [map_getD Prod.fst]
  simp only [sourceMoves,List.map_append,segmentPiece_positions,List.map_singleton]
  cases final <;> rfl

/-- Source-index lookup for all lower cells at once. -/
theorem sourceMove_lower (μ : Mode) (p : Parity) (s : DState) (first final : Bool)
    (i : Fin (lowerPoints 31 0 first).length) :
    sourceMove μ p s first final i.val = lowerMove μ p (keyOf s) first i := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,List.finRange,List.getElem?_ofFn,i.isLt,lowerMove,lowerPosition]

theorem sourceMove_west (μ : Mode) (p : Parity) (s : DState) (first final : Bool)
    (i : Fin 30) :
    sourceMove μ p s first final (47+i.val) =
      (pos (29-(i.val : Int)) 8 5,westTile μ p (keyOf s) i) := by
  have h47 : ¬47+i.val < 47 := by omega
  have h77 : 47+i.val < 77 := by omega
  have h78 : 47+i.val < 78 := by omega
  have hlow : (lowerPiece μ p (keyOf s) first 31 0).length = 47 := by
    simp [lowerPiece,lower_length]
  have hwest : (westPiece μ p (keyOf s) 31 0).length = 30 := by simp [westPiece]
  simp only [sourceMove,sourceMoves,segmentPiece,List.getElem?_append,
    List.length_append,List.length_cons,List.length_nil,hlow,hwest]
  simp only [show 47+30+1 = 78 by decide,show 47+30 = 77 by decide,
    h78,h77,h47,↓reduceIte,Nat.add_sub_cancel_left]
  simp only [westPiece,List.getElem?_map,List.finRange,List.getElem?_ofFn,
    i.isLt,↓reduceDIte,Option.map_some,Option.getD_some]
  rfl

theorem sourceMove_fork (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    sourceMove μ p s first final 77 = (pos (-1) 8 5,middleForkTile μ p (keyOf s)) := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,lower_length]

theorem sourceMove_exit (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    sourceMove μ p s first final 78 = segmentExitMove μ p s final := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,lower_length]

/-- The exact source list and selected exit inherit the coordinate Nodup
certificate; no separate abstract position list is supplied by the caller. -/
theorem sourceMoves_nodup (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    ((sourceMoves μ p s first final).map Prod.fst).Nodup := by
  simp only [sourceMoves,List.map_append,segmentPiece_positions,List.map_singleton]
  have he : (segmentExitMove μ p s final).1 =
      (if final then pos (-1) 8 6 else pos (-1) 8 4) := by cases final <;> rfl
  rw [he]
  exact segment_exit_nodup first final

/-- Distinct valid indices cannot collide in the actual source route. -/
theorem sourceMove_position_injective (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (i j : Nat) (hi : i < 79) (hj : j < 79)
    (heq : (sourceMove μ p s first final i).1 = (sourceMove μ p s first final j).1) :
    i = j := by
  have hi' : i < (sourceMoves μ p s first final).length := by simpa [sourceMoves_length] using hi
  have hj' : j < (sourceMoves μ p s first final).length := by simpa [sourceMoves_length] using hj
  simp only [sourceMove,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj',Option.getD_some]
      at heq
  have hnodup := sourceMoves_nodup μ p s first final
  apply (hnodup.getElem_inj_iff (hi := by simpa only [List.length_map] using hi')
    (hj := by simpa only [List.length_map] using hj')).mp
  rw [List.getElem_map,List.getElem_map]
  exact heq

end Tile.Construction.Passes.Delay.SegmentIndexed



end

-- source: Tile.Construction.Passes.Delay.HeadGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

/-- The head plus the next-generation LU has no repeated position. -/
theorem head_exit_nodup : (headGeom ++ [pos (-1) 18 1]).Nodup := by decide

/-- The initial reset-fork parent is separate from the entire route. -/
theorem head_parent_fresh : pos (-1) 8 5 ∉ headGeom ++ [pos (-1) 18 1] := by decide

end Tile.Construction.Passes.Delay.HeadGeometry



end

-- source: Tile.Construction.Passes.Delay.PrefixGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (cleanAfter cleanCorners)

theorem natAbs_nonpos (z : Int) (hz : z ≤ 0) :
    (z.natAbs : Int) = -z := by
  rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]

/-- A signed unit-step index lies in its source-open integer interval. -/
theorem step_mem (a b : Int) (i : Nat) (hi : i < (b-a).natAbs) :
    InSegment a b (a + (if 0 < b-a then 1 else -1) * ((i+1 : Nat) : Int)) := by
  have hiZ : (i : Int) < ((b-a).natAbs : Int) := by omega
  by_cases hp : 0 < b-a
  · rw [Int.natAbs_of_nonneg (show 0 ≤ b-a by omega)] at hiZ
    simp only [if_pos hp, one_mul, Nat.cast_add, Nat.cast_one, InSegment]
    exact Or.inl ⟨by omega, by omega⟩
  · rw [natAbs_nonpos (b-a) (by omega)] at hiZ
    simp only [if_neg hp, neg_one_mul, Nat.cast_add, Nat.cast_one, InSegment]
    exact Or.inr ⟨by omega, by omega⟩

/-- Membership is bounded on the varying coordinate, with the other two
coordinates fixed. The source endpoint is excluded even on descending runs. -/
theorem axisSegment_mem (a b q : Pt) (hq : q ∈ axisSegment a b) :
    if a.1 ≠ b.1 then q.2 = a.2 ∧ InSegment a.1 b.1 q.1
    else if a.2.1 ≠ b.2.1 then
      q.1 = a.1 ∧ q.2.2 = a.2.2 ∧ InSegment a.2.1 b.2.1 q.2.1
    else q.1 = a.1 ∧ q.2.1 = a.2.1 ∧ InSegment a.2.2 b.2.2 q.2.2 := by
  by_cases hx : a.1 = b.1
  · by_cases hy : a.2.1 = b.2.1
    · simp only [axisSegment, ← hx, ← hy, sub_self, ne_eq, not_true_eq_false,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [hx, hy] using step_mem a.2.2 b.2.2 i (List.mem_range.mp hi)
    · have hy' : b.2.1 - a.2.1 ≠ 0 := by omega
      simp only [axisSegment, ← hx, sub_self, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hq
      rw [if_pos hy'] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [hx, hy] using step_mem a.2.1 b.2.1 i (List.mem_range.mp hi)
  · have hx' : b.1 - a.1 ≠ 0 := by omega
    simp only [axisSegment, bne_iff_ne] at hq
    rw [if_pos hx'] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    simpa [hx] using step_mem a.1 b.1 i (List.mem_range.mp hi)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (prefixPoints tailPoints excursionPoints depositOffset)

end Tile.Construction.Passes.Delay.PrefixGeometry



end

-- source: Tile.Construction.Passes.Delay.StagePrefixBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StagePrefixBoundary

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

theorem polyline_head (a : RPt) (xs : List RPt) :
    a :: (polyline (a :: xs)).drop 1 = polyline (a :: xs) := by
  cases xs <;> rfl

/-- Removing adjacent duplicate corners preserves the source polyline. -/
theorem polyline_cleanAfter (a : RPt) (xs : List RPt) :
    polyline (a :: cleanAfter a xs) = polyline (a :: xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih =>
    by_cases hab : b = a
    · subst b
      rw [cleanAfter,if_pos rfl,ih]
      simp only [polyline,axisSegment,sub_self,ne_eq,not_true_eq_false,
        Bool.false_eq_true,if_false,Int.natAbs_zero,List.range_zero,List.map_nil,
        List.nil_append]
      exact (polyline_head a rest).symm
    · rw [cleanAfter,if_neg hab]
      simp only [polyline]
      rw [ih]

theorem polyline_clean (xs : List RPt) :
    polyline (cleanCorners xs) = polyline xs := by
  cases xs with
  | nil => rfl
  | cons a rest => exact polyline_cleanAfter a rest

theorem constant_yz (a b q : RPt) (hy : a.2.1 = b.2.1) (hz : a.2.2 = b.2.2)
    (hq : q ∈ axisSegment a b) : q.2.1 = a.2.1 ∧ q.2.2 = a.2.2 := by
  by_cases hx : b.1-a.1 = 0
  · simp [axisSegment,hx,←hy,←hz] at hq
  · have hm : q ∈ (List.range (b.1-a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1-a.1 then 1 else -1) * ((i+1 : Nat) : Int),a.2.1,a.2.2)) := by
      simpa [axisSegment,hx] using hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨rfl,rfl⟩

theorem edge_region (a b : RPt) (h : GoodEdge a b) :
    ∀ q ∈ axisSegment a b, ExcursionRegion q := by
  intro q hq
  have hx := axisSegment_x_between a b q hq
  rcases h with ⟨ha,hb,hi | he⟩
  · simp only [ExcursionRegion] at ha hb ⊢
    constructor
    · omega
    · intro hq; omega
  · have hyz := constant_yz a b q he.1 he.2 hq
    simp only [ExcursionRegion] at ha hb ⊢
    constructor
    · omega
    · intro hq
      by_cases hA : a.1 ≤ 32
      · have := ha.2 hA; omega
      · have hB : b.1 ≤ 32 := by omega
        have := hb.2 hB; omega

theorem polyline_region (xs : List RPt) (h : GoodPath xs) :
    ∀ q ∈ polyline xs, ExcursionRegion q := by
  induction xs with
  | nil => simp [polyline]
  | cons a xs ih =>
    intro q hq
    cases xs with
    | nil =>
      have he : q = a := by simpa [polyline] using hq
      subst q
      exact h
    | cons b rest =>
      simp only [polyline,List.mem_cons,List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h.1.1
      · exact edge_region a b h.1 q hs
      · exact ih h.2 q (List.mem_of_mem_drop ht)

/-- The source corners prove this invariant for every offset, including
first/final spellings. No output-phase enumeration is required. -/
theorem excursion_region (ph : Nat) (bit first final : Bool) :
    ∀ q ∈ excursionPoints 31 0 ph bit first final, ExcursionRegion q := by
  unfold excursionPoints
  rw [polyline_clean]
  apply polyline_region
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners,GoodPath,GoodEdge,ExcursionRegion] <;> omega

theorem excursion_boundary (ph : Nat) (bit first final : Bool) :
    ∀ q ∈ excursionPoints 31 0 ph bit first final, BoundaryRegion (pointPosition q) := by
  intro q hq
  have h := excursion_region ph bit first final q hq
  simp only [ExcursionRegion] at h
  change 31 ≤ q.1 ∧ (q.1 ≤ 32 → 2 ≤ q.2.1 ∧ q.2.1 ≤ 8 ∧
    0 ≤ q.2.2 ∧ q.2.2 ≤ 5 ∧ (q.2.1 = 2 ∨ q.2.2 = 5))
  constructor
  · exact h.1
  · intro hx
    have hh := h.2 hx
    omega

theorem tail_boundary (fromZ1 : Bool) :
    ∀ q ∈ tailPoints 31 0 fromZ1, BoundaryRegion (pointPosition q) := by
  cases fromZ1 <;> decide

/-- The boundary invariant is independent of controller validity: only the
source path constructor is used. -/
theorem serial_boundary (k : DKey) :
    ∀ q ∈ serialPrefixPositions k, BoundaryRegion q := by
  have hp : ∀ r ∈ prefixPoints 31 0 k, BoundaryRegion (pointPosition r) := by
    cases k with
    | dormant => simp [prefixPoints]
    | idle ph => exact tail_boundary false
    | deposit ph bit first final =>
      cases final
      · intro r hr
        simp only [prefixPoints,Bool.false_eq_true,if_false,List.mem_append] at hr
        rcases hr with he | ht
        · exact excursion_boundary ph bit first false r he
        · exact tail_boundary true r (List.mem_of_mem_drop ht)
      · exact excursion_boundary ph bit first true
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  exact hp _ (List.getElem_mem i.isLt)

end Tile.Construction.Passes.Delay.StagePrefixBoundary



end

-- source: Tile.Construction.Passes.Delay.SegmentIndexedGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentIndexedGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentIndexed

theorem segmentPosition_eq (first final : Bool) (n : Nat) (hn : n < 79) :
    segmentPosition first final n = indexedPosition first final n := by
  -- Projection is independent of control; instantiate the universal source
  -- lookup theorem once, then discard its tile component.
  rw [← sourceMove_position .D .even Tile.Construction.Passes.Delay.Control.initial first final n]
  by_cases hl : n < (lowerPoints 31 0 first).length
  · rw [sourceMove_lower .D .even Tile.Construction.Passes.Delay.Control.initial first final ⟨n,hl⟩]
    simp only [Tile.Construction.Passes.Delay.SegmentRoute.lowerMove,indexedPosition,hl,dite_true]
  · have hn47 : ¬n < 47 := by simpa only [lower_length] using hl
    by_cases hw : n < 77
    · have hi : n-47 < 30 := by omega
      have he : 47+(n-47) = n := by omega
      have hlookup := sourceMove_west .D .even Tile.Construction.Passes.Delay.Control.initial first
          final ⟨n-47,hi⟩
      simp only [he] at hlookup
      rw [hlookup]
      simp only [indexedPosition,hl,dite_false,hw,ite_true]
    · have hc : n = 77 ∨ n = 78 := by omega
      rcases hc with rfl | rfl
      · rw [sourceMove_fork]
        simp [indexedPosition,lower_length]
      · rw [sourceMove_exit]
        cases final <;> simp [indexedPosition,lower_length,segmentExitMove]

theorem lower_edge_geometry (first final : Bool) :
    ∀ n : Fin 47,
      nbr (indexedPosition first final n.val) (segmentOutput first final n.val) =
        indexedPosition first final (n.val+1) ∧
      nbr (indexedPosition first final n.val) (segmentInput first n.val) =
        (if n.val = 0 then pos 31 8 5 else indexedPosition first final (n.val-1)) := by
  cases first <;> cases final <;> decide

theorem west_fork_edge_geometry (first final : Bool) :
    ∀ n : Fin 31,
      nbr (indexedPosition first final (47+n.val)) (segmentOutput first final (47+n.val)) =
        indexedPosition first final (47+n.val+1) ∧
      nbr (indexedPosition first final (47+n.val)) (segmentInput first (47+n.val)) =
        indexedPosition first final (47+n.val-1) := by
  cases first <;> cases final <;> decide

/-- Every edge of the exact indexed source list has its intended unit
neighbor and occupied predecessor, including the selected exit. -/
theorem segment_edge_geometry (first final : Bool) (n : Nat) (hn : n < 78) :
    nbr (segmentPosition first final n) (segmentOutput first final n) =
      segmentPosition first final (n+1) ∧
    nbr (segmentPosition first final n) (segmentInput first n) =
      (if n = 0 then pos 31 8 5 else segmentPosition first final (n-1)) := by
  rw [segmentPosition_eq first final n (by omega),
    segmentPosition_eq first final (n+1) (by omega),
    segmentPosition_eq first final (n-1) (by omega)]
  by_cases hl : n < 47
  · exact lower_edge_geometry first final ⟨n,hl⟩
  · have hw : n-47 < 31 := by omega
    have he : 47+(n-47) = n := by omega
    simpa only [he,show n ≠ 0 by omega,↓reduceIte] using
      west_fork_edge_geometry first final ⟨n-47,hw⟩

theorem lower_initial_vacant (first final : Bool) :
    ∀ n : Fin 47, indexedPosition first final n.val ∉ segmentInitial final := by
  cases first <;> cases final <;> decide

theorem west_fork_exit_initial_vacant (first final : Bool) :
    ∀ n : Fin 32, indexedPosition first final (47+n.val) ∉ segmentInitial final := by
  cases first <;> cases final <;> decide

theorem segment_initial_vacant (first final : Bool) (n : Nat) (hn : n < 79) :
    segmentPosition first final n ∉ segmentInitial final := by
  rw [segmentPosition_eq first final n hn]
  by_cases hl : n < 47
  · exact lower_initial_vacant first final ⟨n,hl⟩
  · have hw : n-47 < 32 := by omega
    have he : 47+(n-47) = n := by omega
    simpa only [he] using west_fork_exit_initial_vacant first final ⟨n-47,hw⟩

end Tile.Construction.Passes.Delay.SegmentIndexedGeometry



end

-- source: Tile.Construction.Passes.Delay.StageBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StageBoxes

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Positions

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StageNear

/-- A collision belongs to both clipped lists. -/
theorem apart_of_clip (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B)
    (h : NearApart (clip RB m n A) (clip RA (-m) (-n) B) m n) :
    NearApart A B m n := by
  intro q hq r hr heq
  apply h q (List.mem_filter.mpr ⟨hq,?_⟩) r (List.mem_filter.mpr ⟨hr,?_⟩) heq
  · simp only [decide_eq_true_eq]
    rw [heq]
    exact hB r hr
  · simp only [decide_eq_true_eq]
    have hback : Position.translate (pos (32 * -m) (17 * -n) 0) r = q := by
      rw [← heq]
      funext i
      fin_cases i <;> simp [Position.translate_apply,pos] <;> ring
    rw [hback]
    exact hA q hq

theorem segment_rect (first : Bool) : Encloses segmentRect (segmentPositions first) := by
  unfold Encloses
  cases first <;> decide

theorem head_rect : Encloses headRect headGeom := by
  unfold Encloses
  decide

/-- Disjoint x intervals suffice at any generation offset. -/
theorem apart_of_x (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B) (hx : RB.xhi < RA.xlo + 32*m) :
    NearApart A B m n := by
  intro q hq r hr heq
  have ha := hA q hq
  have hb := hB r hr
  have he := congrFun heq 0
  simp only [InRect] at ha hb
  simp [Position.translate_apply,pos] at he
  omega

/-- Same-generation segments do not reach west beyond the reset head. -/
theorem segment_same_head_apart (first : Bool) (m : Int) (hm : m = 0 ∨ m = 1) :
    NearApart (segmentPositions first) headGeom m 0 := by
  rcases hm with rfl | rfl
  · apply apart_of_clip _ _ segmentRect headRect _ _ (segment_rect first) head_rect
    unfold NearApart
    cases first <;> decide
  · exact apart_of_x _ _ _ _ _ _ (segment_rect first) head_rect (by decide)

end Tile.Construction.Passes.Delay.StageBoxes



end

-- source: Tile.Construction.Passes.Delay.SegmentConsumer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute

open Tile.Construction.Passes.Delay.SegmentStarts Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.SegmentIndexed

open Tile.Construction.Passes.Delay.SegmentIndexedGeometry

open Tile.Construction.Passes.Delay.IndexedRoute Tile.Construction.Passes.Delay.Inventory

/-- Every future source position is vacant at the current driver cut. -/
theorem source_future_vacant (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n m : Nat) (hnm : n ≤ m) (hm : m < 79) :
    (sourceMove μ p s first final m).1 ∉ segmentOccupied μ p s first final n := by
  intro h
  rcases Finset.mem_union.mp h with hinit | hprefix
  · rw [sourceMove_position] at hinit
    exact segment_initial_vacant first final m hm hinit
  · obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hprefix
    have hjn : j < n := Finset.mem_range.mp hj
    have hidx := sourceMove_position_injective μ p s first final j m (by omega) hm heq
    omega

/-- The input neighbor is the initial fork parent or the immediately
preceding source cell, already present in the accumulated cut. -/
theorem source_predecessor_occupied (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) (hn : n < 78) :
    nbr (sourceMove μ p s first final n).1 (segmentInput first n) ∈
      segmentOccupied μ p s first final n := by
  rw [sourceMove_position,(segment_edge_geometry first final n hn).2]
  by_cases hz : n = 0
  · simp only [hz,ite_true]
    apply Finset.mem_union.mpr
    left
    simp [segmentInitial]
  · simp only [hz,ite_false]
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_image.mpr
    refine ⟨n-1,Finset.mem_range.mpr (by omega),?_⟩
    exact sourceMove_position μ p s first final (n-1)

/-- Indexed incoming sets are the family fibre when the source face has
positive glue strength. -/
theorem indexedIncoming_singleton (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (tile target : PhysicalTile 3 Label) (out : Direction 3) (g : Label)
    (hface : tile out = some g)
    (hfibre : delayFamily.fibre out.opposite (some g) = {target}) :
    indexedIncoming S (canonicalIndex S.tileSet) tile out = {target} := by
  simp only [indexedIncoming,hface,hpositive,↓reduceIte]
  ext t
  rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
    (canonicalIndex_checkB S.tileSet) (out.opposite,some g) t]
  rw [hstock,← Tile.Construction.Family.Family.mem_fibre,hfibre]

/-- Every source output has exactly its indexed next tile as receiver.
The internal ranges share one proof each; only the three source splices
and selected fork exit require boundary cases. -/
theorem source_edge_receiver (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first final : Bool) (n : Nat) (hn : n < 78) :
    ∃ g : Label,
      (sourceMove μ p s first final n).2 (segmentOutput first final n) = some g ∧
      delayFamily.fibre (segmentOutput first final n).opposite (some g) =
        {(sourceMove μ p s first final (n+1)).2} := by
  by_cases hl : n < (lowerPoints 31 0 first).length
  · let i : Fin (lowerPoints 31 0 first).length := ⟨n,hl⟩
    have hout : segmentOutput first final n = lowerOutgoing first i := by
      simp [segmentOutput,hl,i]
    rw [hout,sourceMove_lower μ p s first final i]
    by_cases hnext : n+1 < (lowerPoints 31 0 first).length
    · rw [sourceMove_lower μ p s first final ⟨n+1,hnext⟩]
      exact ⟨.route μ p (keyOf s) (.lowerEdge first n),
        lower_output_face μ p (keyOf s) first i hnext,
        delayFamily_lowerEdge_fibre μ p s hs first i hnext⟩
    · have hn46 : n = 46 := by have hlen := lower_length first; omega
      have hdir : lowerOutgoing first i = xm := by simp [lowerOutgoing,i,hnext]
      rw [hdir]
      have hnextMove := sourceMove_west μ p s first final ⟨0,by decide⟩
      simp only [Nat.add_zero] at hnextMove
      rw [hn46,hnextMove]
      refine ⟨.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .entrance),
        lower_final_output μ p (keyOf s) first i hnext,?_⟩
      simpa [Tile.Construction.Passes.Delay.West.incoming,xm,xp,Direction.opposite,
          AxisSign.opposite] using
        Tile.Construction.Passes.Delay.StructuralWestJoint.delayFamily_west_fibre μ p s
            ⟨0,by decide⟩ hs
  · have hn47 : 47 ≤ n := by have hlen := lower_length first; omega
    by_cases hw : n < 77
    · let i : Fin 30 := ⟨n-47,by omega⟩
      have he : n = 47+i.val := by dsimp [i]; omega
      have hout : segmentOutput first final n = xm := by simp [segmentOutput,hl,hw]
      rw [hout,he,sourceMove_west μ p s first final i]
      by_cases hi : i.val+1 < 30
      · have hadd : 47+i.val+1 = 47+(i.val+1) := by omega
        rw [hadd,sourceMove_west μ p s first final ⟨i.val+1,hi⟩]
        refine ⟨.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s)
          (Tile.Construction.Passes.Delay.West.incoming ⟨i.val+1,hi⟩)),?_,?_⟩
        · have hf := (Tile.Construction.Passes.Delay.West.west_edge_matches μ p (keyOf s) i
            hi).trans
            (Tile.Construction.Passes.Delay.West.west_faces μ p (keyOf s) ⟨i.val+1,hi⟩).1
          simp only [westTile,hf,Option.map_some]
        · simpa [xm,xp,Direction.opposite,AxisSign.opposite] using
            Tile.Construction.Passes.Delay.StructuralWestJoint.delayFamily_west_fibre
            μ p s ⟨i.val+1,hi⟩ hs
      · have hi29 : i = ⟨29,Nat.lt_succ_self 29⟩ := by
          apply Fin.ext
          change i.val = 29
          have h := i.isLt
          omega
        simp only [hi29,Fin.val_mk]
        rw [show (47 : Nat)+29+1 = 77 by omega,sourceMove_fork]
        refine ⟨.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive),?_,?_⟩
        · simp only [westTile,Tile.Construction.Passes.Delay.West.west_last_out,Option.map_some]
        · simpa [xm,xp,Direction.opposite,AxisSign.opposite] using delayFamily_west_arrive_fibre μ p
            s hs
    · have hn77 : n = 77 := by omega
      subst n
      rw [sourceMove_fork,sourceMove_exit]
      cases final
      · refine ⟨.route μ p (keyOf s) (.lowerStart false),?_,?_⟩
        · simp [segmentOutput,lower_length,middleForkTile,xp,zm,zp]
        · simpa [segmentOutput,lower_length,segmentExitMove,zm,zp,Direction.opposite,
            AxisSign.opposite] using
            delayFamily_lowerStart_fibre μ p s hs false
      · refine ⟨.route μ p (keyOf s) .upperStart,?_,?_⟩
        · simp [segmentOutput,lower_length,middleForkTile,xp,zm,zp]
        · simpa [segmentOutput,lower_length,segmentExitMove,zm,zp,Direction.opposite,
            AxisSign.opposite] using
            delayFamily_upperStart_fibre μ p s hs

/-- Every nonselected face is empty or blocked by the exact accumulated
cut. At the middle fork, the carried guard blocks its unselected exit. -/
theorem source_other_blocked (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) (hn : n < 78) (d : Direction 3)
    (hout : d ≠ segmentOutput first final n) :
    nbr (sourceMove μ p s first final n).1 d ∈ segmentOccupied μ p s first final n ∨
      (sourceMove μ p s first final n).2 d = none := by
  by_cases hin : d = segmentInput first n
  · left; subst d
    exact source_predecessor_occupied μ p s first final n hn
  · by_cases hl : n < (lowerPoints 31 0 first).length
    · right
      rw [sourceMove_lower μ p s first final ⟨n,hl⟩]
      apply lower_other_empty
      · simpa only [segmentInput,hl,dite_true] using hin
      · simpa only [segmentOutput,hl,dite_true] using hout
    · have hn47 : 47 ≤ n := by have hlen := lower_length first; omega
      have hxp : d ≠ xp := by simpa only [segmentInput,hl,dite_false] using hin
      by_cases hw : n < 77
      · right
        let i : Fin 30 := ⟨n-47,by omega⟩
        have he : 47+i.val = n := by dsimp [i]; omega
        have hm := sourceMove_west μ p s first final i
        rw [he] at hm
        rw [hm]
        have hxm : d ≠ xm := by simpa only [segmentOutput,hl,dite_false,hw,ite_true] using hout
        simp [westTile,Tile.Construction.Passes.Delay.West.westTile,hxp,hxm]
      · have hn77 : n = 77 := by omega
        subst n
        rw [sourceMove_fork]
        have hsel : d ≠ (if final then zp else zm) := by
          simpa [segmentOutput,lower_length] using hout
        by_cases hguard : d = (if final then zm else zp)
        · left
          subst d
          have hg : nbr (pos (-1) 8 5) (if final then zm else zp) =
              (if final then pos (-1) 8 4 else pos (-1) 8 6) := by cases final <;> decide
          rw [hg]
          apply Finset.mem_union.mpr
          left
          simp [segmentInitial]
        · right
          cases final <;> simp_all [middleForkTile]

/-- One local step for an arbitrary source segment index, with all cut
premises discharged by actual prefix occupancy. -/
theorem source_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first final : Bool) (n : Nat) (hn : n < 78) :
    LocalStepOK S (canonicalIndex S.tileSet) (segmentOccupied μ p s first final n)
      ⟨sourceMove μ p s first final n,segmentOutput first final n,
        sourceMove μ p s first final (n+1)⟩ := by
  refine ⟨?_,source_future_vacant μ p s first final n (n+1) (by omega) (by omega),?_,?_⟩
  · simpa only [sourceMove_position] using (segment_edge_geometry first final n hn).1
  · obtain ⟨g,hface,hfibre⟩ := source_edge_receiver μ p s hs first final n hn
    exact indexedIncoming_singleton S hstock hpositive _ _ _ g hface hfibre
  · intro d hd
    obtain hblocked | hempty := source_other_blocked μ p s first final n hn d hd
    · exact Or.inl hblocked
    · right
      simp [indexedIncoming,hempty]

/-- The complete actual reset segment, including its selected exit, is a
route from the exact parent/guard cut. One indexed induction covers all 79
placements; no external vacancy, Nodup or receiver premises are carried. -/
theorem segment_route_ok (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (segmentInitial final)
      (segmentPiece μ p (keyOf s) first 31 0 ++ [segmentExitMove μ p s final]) := by
  change RouteOK S (canonicalIndex S.tileSet) (segmentInitial final)
    (sourceMoves μ p s first final)
  rw [sourceMoves_eq_range]
  have h := indexed_range_route S (canonicalIndex S.tileSet)
    (sourceMove μ p s first final) (segmentOccupied μ p s first final) 79
    (fun k => rangeOccupied_succ _ _ k)
    (fun k hk => ⟨segmentOutput first final k,
      source_localStep S hstock hpositive μ p s hs first final k (by omega)⟩)
    79 0 (by omega)
  have hzero : segmentOccupied μ p s first final 0 = segmentInitial final := by
    simp [segmentOccupied,rangeOccupied]
  have hrange : List.range' 0 79 = List.range 79 := by decide
  simpa only [hzero,hrange] using h

end Tile.Construction.Passes.Delay.SegmentConsumer



end

-- source: Tile.Construction.Passes.Delay.StagePrefixContacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StagePrefixContacts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Positions

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StageNear

open Tile.Construction.Passes.Delay.StageBoxes

open Tile.Construction.Passes.Delay.StagePrefixBoundary

theorem apart_of_boundary (A B : List (Position 3)) (m n : Int)
    (hA : ∀ q ∈ A, BoundaryRegion q)
    (hB : ∀ r ∈ B, ¬BoundaryRegion (Position.translate (pos (-32*m) (-17*n) 0) r)) :
    NearApart A B m n := by
  intro q hq r hr heq
  apply hB r hr
  have hback : Position.translate (pos (-32*m) (-17*n) 0) r = q := by
    rw [← heq]
    funext i
    fin_cases i <;> simp [Position.translate_apply,pos] <;> ring
  rw [hback]
  exact hA q hq

/-- Only a first segment can occupy column zero below a serial piece.
The middle-segment marker is therefore excluded at this particular offset. -/
theorem boundary_segment_apart (A : List (Position 3))
    (hA : ∀ q ∈ A, BoundaryRegion q) (first : Bool) (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1)
    (hfirst : m = 0 → n = 1 → first = true) :
    NearApart A (segmentPositions first) m n := by
  apply apart_of_boundary A _ m n hA
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl | rfl <;> cases first
  all_goals first | (have h := hfirst rfl rfl; cases h; done) | decide

/-- Heads are entirely west of the source serial boundary. -/
theorem boundary_head_apart (A : List (Position 3))
    (hA : ∀ q ∈ A, BoundaryRegion q) (m n : Int) (hm : 0 ≤ m) :
    NearApart A headGeom m n := by
  apply apart_of_boundary A _ m n hA
  intro r hr hreg
  have h := head_rect r hr
  have hx := hreg.1
  have hrx : r 0 ≤ 1 := h.2.1
  simp [Position.translate_apply,pos] at hx
  omega

end Tile.Construction.Passes.Delay.StagePrefixContacts



end

-- source: Tile.Construction.Passes.Delay.RouteDriver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.RouteDriver

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute

open Tile.Construction.Passes.Delay.SegmentStarts Tile.Construction.Passes.Delay.SegmentIndexed

open Tile.Construction.Passes.Delay.SegmentConsumer Tile.Construction.Passes.Delay.Inventory

theorem lower_boundary_bounds (first : Bool) :
    ∀ i : Fin (lowerPoints 31 0 first).length,
      -1 ≤ lowerPosition first i 0 ∧ lowerPosition first i 0 ≤ 32 ∧
      (lowerPosition first i 0 ≤ 0 → lowerPosition first i 2 = 5) ∧
      (31 ≤ lowerPosition first i 0 → lowerPosition first i 2 ≠ 5) := by
  cases first <;> decide

/-- Only z=5 occurs on the low x boundary; z=5 is absent on the high
boundary. Along with x bounds, this separates translated adjacent segments. -/
theorem segment_boundary_bounds (first : Bool) (q : Position 3)
    (hq : q ∈ segmentPositions first) :
    -1 ≤ q 0 ∧ q 0 ≤ 32 ∧ (q 0 ≤ 0 → q 2 = 5) ∧ (31 ≤ q 0 → q 2 ≠ 5) := by
  simp only [segmentPositions,List.mem_append,or_assoc] at hq
  rcases hq with hlow | hwest | hfork
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hlow
    exact lower_boundary_bounds first i
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hwest
    have hib : (i.val : Int) ≤ 29 := by exact_mod_cast (show i.val ≤ 29 by omega)
    have hia : (0 : Int) ≤ i.val := by exact_mod_cast Nat.zero_le i.val
    dsimp [pos]
    omega
  · simp only [List.mem_singleton] at hfork
    subst q
    decide

theorem template_bounds (μ : Mode) (p : Parity) (s : DState)
    (first b : Bool) (q : PhysicalMove 3 Label)
    (hq : q ∈ (routeDriver μ p s).template first b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 32 ∧ (q.1 0 ≤ 0 → q.1 2 = 5) ∧
      (31 ≤ q.1 0 → q.1 2 ≠ 5) := by
  have hp := List.mem_map_of_mem (f := Prod.fst) hq
  change q.1 ∈ (segmentPiece μ p (keyOf s) first 31 0).map Prod.fst at hp
  rw [segmentPiece_positions] at hp
  exact segment_boundary_bounds first q.1 hp

set_option backward.isDefEq.respectTransparency false in
/-- The exact structural counterpart of the reset-route consumer's seven
Driver obligations. Its key is witnessed by the actual source DState. -/
theorem route_obligations (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    (routeDriver μ p s).Obligations S (canonicalIndex S.tileSet) where
  head_first := by
    intro first b
    have hn : 0 < (lowerPoints 31 0 first).length := by rw [lower_length]; decide
    have hh : (lowerPiece μ p (keyOf s) first 31 0).head? =
        some (lowerMove μ p (keyOf s) first (lowerZero first)) := by
      simp [lowerPiece,List.head?_map,List.head?_eq_getElem?,List.finRange,
        List.getElem?_ofFn,hn,lowerMove,lowerPosition,lowerZero]
    simpa [routeDriver,segmentPiece,List.head?_append,hh] using hh
  nodup := by
    intro first b final hlive
    exact sourceMoves_nodup μ p s first final
  route := by
    intro first b final hlive
    have h := segment_route_ok S hstock hpositive μ p s hs first final
    have hc : (routeDriver μ p s).carried first b final ∪
        (routeDriver μ p s).parent first b final = segmentInitial final := by
      ext q
      simp [routeDriver,segmentInitial,or_comm]
    rw [hc]
    exact h
  exit_nonfinal := by
    intro first b b'
    change lowerMove μ p (keyOf s) false (lowerZero false) =
      translateMove (pos 32 0 0) (segmentExitMove μ p s false)
    simp only [lowerMove,segmentExitMove,Bool.false_eq_true,ite_false,translateMove]
    congr 1
    ext i
    fin_cases i <;> decide
  parent_produced := by
    intro first b b' final q hq
    change q ∈ ({pos 31 8 5} : Finset (Position 3)) at hq
    simp only [Finset.mem_singleton] at hq
    subst q
    refine ⟨(pos (-1) 8 5,middleForkTile μ p (keyOf s)),?_,?_⟩
    · change _ ∈ segmentPiece μ p (keyOf s) first 31 0
      simp [segmentPiece]
    · change pos 31 8 5 = Position.translate (pos 32 0 0) (pos (-1) 8 5)
      ext i
      fin_cases i <;> decide
  separated := by
    intro j hj first b first' b' q hq q' hq' heq
    obtain ⟨hlo,hhi,hleft,hright⟩ := template_bounds μ p s first b q hq
    obtain ⟨hlo',hhi',hleft',hright'⟩ := template_bounds μ p s first' b' q' hq'
    have hx := congrFun heq 0
    have hz := congrFun heq 2
    simp [Position.translate_apply,Driver.origin_apply,routeDriver,pos] at hx hz
    have hj' : (1 : Int) ≤ j := by exact_mod_cast hj
    have hlow : q.1 0 ≤ 0 := by omega
    have hhigh : 31 ≤ q'.1 0 := by omega
    exact hright' hhigh (by have h := hleft hlow; omega)
  exit_separated := by
    intro j hj first b first' b' hlive q hq heq
    obtain ⟨hlo,hhi,hleft,hright⟩ := template_bounds μ p s first b q hq
    have hx := congrFun heq 0
    simp [Position.translate_apply,Driver.origin_apply,routeDriver,segmentExitMove,pos] at hx
    have hj' : (1 : Int) ≤ j := by exact_mod_cast hj
    omega

end Tile.Construction.Passes.Delay.RouteDriver



end

-- source: Tile.Construction.Passes.Delay.PrefixIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.PrefixGeometry Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Delay.PrefixReceivers Tile.Construction.Passes.Delay.IndexedRoute

theorem pointPosition_injective : Function.Injective pointPosition := by
  intro a b h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,byy,bz⟩
  simp [pointPosition,pos] at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

end Tile.Construction.Passes.Delay.PrefixIndexed



end

-- source: Tile.Construction.Passes.Delay.ContinuingGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ContinuingGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.PrefixGeometry Tile.Construction.Passes.Delay.PrefixAdjacency

/-- The continuing excursion's low-x column is only its y=2 launch and return. -/
theorem excursion_avoids (v : Int) (bit first : Bool) (z : Int) :
    (31,8,z) ∉ polyline (excursionCorners 31 0 v bit first false) := by
  have hb : 0 ≤ (if bit then (0:Int) else 1) ∧ (if bit then (0:Int) else 1) ≤ 1 := by
    split_ifs <;> norm_num
  cases first <;> dsimp [excursionCorners] <;>
    generalize he : (if bit then (0:Int) else 1) = b at hb ⊢
  all_goals
    simp only [polyline,List.cons_append,List.drop_succ_cons,List.drop_zero,List.append_nil]
    simp only [List.mem_cons,List.mem_append,not_or]
    repeat' constructor
    all_goals intro hm
    all_goals first
    | (solve | norm_num at hm)
    | (have hc := axisSegment_mem _ _ _ hm
       clear hm
       norm_num at hc <;> (try split_ifs at hc) <;>
         simp only [InSegment,Prod.ext_iff] at hc <;> norm_num at * <;> omega)

/-- Neither fork, lower start, nor cap belongs to the source serial prefix. -/
theorem prefix_avoids (s : DState) (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) =
    true)
    (z : Int) : (31,8,z) ∉ prefixPoints 31 0 (keyOf s) := by
  cases hk : keyOf s with
  | dormant => simp [prefixPoints]
  | idle ph =>
    simp only [prefixPoints]
    simp [tailPoints,polyline,axisSegment,List.range_succ_eq_map]
  | deposit ph bit first final =>
    have hf : final = false := by
        cases final <;> simp_all [Tile.Construction.Passes.Delay.West.continuing]
    subst final
    simp only [prefixPoints,Bool.false_eq_true,↓reduceIte,List.mem_append,not_or]
    constructor
    · simpa [excursionPoints,polyline_cleanCorners] using excursion_avoids (depositOffset ph) bit
        first z
    · simp [tailPoints,polyline,axisSegment,List.range_succ_eq_map]

end Tile.Construction.Passes.Delay.ContinuingGeometry



end

-- source: Tile.Construction.Passes.Delay.ContinuingIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ContinuingIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.PrefixIndexed (count pointPosition_injective)

open Tile.Construction.Passes.Delay.IndexedRoute Tile.Construction.Passes.Delay.ContinuingGeometry

/-- Column exclusion transfers through the exact source placement map. -/
theorem prefix_position_avoids (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (z : Int) :
    pos 31 8 z ∉ (prefixPiece μ p (keyOf s) 31 0).map Prod.fst := by
  rw [prefixPiece_positions]
  intro h
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  apply prefix_avoids s hs z
  have hp : point (prefixPoints 31 0 (keyOf s)) i = (31,8,z) :=
    pointPosition_injective he
  rw [←hp]
  exact List.getElem_mem _

end Tile.Construction.Passes.Delay.ContinuingIndexed



end

-- source: Tile.Construction.Passes.Delay.Stage
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StagePrefixContacts

open Tile.Construction.Passes.Delay.StagePrefixBoundary

open Tile.Construction.Passes.Delay.StageBoxes

open Tile.Construction.Passes.Delay.StageNear

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey isOutPhase)

theorem route_origin (μ : Mode) (p : Parity) (key : DState) (k : ℕ) :
    (routeDriver μ p key).origin k = ofs (32 * k) 0 := by
  funext i
  rw [Driver.origin_apply]
  fin_cases i <;> simp [routeDriver, Tile.Construction.Passes.Delay.RouteDriver.routeDriver,
                      pos] <;> ring

section Keys

variable {w : List Bool}

end Keys

section Cells

variable (p0 : Parity) (w : List Bool)

end Cells

section Apart

variable {p0 : Parity} {w : List Bool} {c : Position 3} {g g' : ℕ}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end Apart

end Tile.Construction.Passes.Delay.Stage



end

-- source: Tile.Construction.Passes.Delay.StageJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage.J

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Delay

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey)

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

noncomputable section

theorem refDly_tileSet : refDly.tileSet = delayFamily.stock := rfl

theorem refDly_pos : ∀ g, 0 < refDly.glue.strength g := fun _ => Nat.one_pos

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

variable (f U) (μ : Mode) (p0 : Parity) (w : List Bool)

variable {f U μ p0 w}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end

end Tile.Construction.Passes.Delay.Stage.J



end

-- source: Tile.Construction.Reset.Nodup
section

set_option autoImplicit false

namespace Tile.Construction.Reset.Nodup

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

/-- Position distinctness needs only local template distinctness and geometric
separation; route and inventory certificates play no part. -/
theorem pass_positions_nodup_of_geometry
    {d : ℕ} {A : Type} [DecidableEq A]
    (S : System d A) (G : Driver d A)
    (hlocal : ∀ s b, ((G.template s b).map Prod.fst).Nodup)
    (hseparated : ∀ j, 1 ≤ j → ∀ s b s' b',
      ∀ q ∈ G.template s b, ∀ q' ∈ G.template s' b',
      Position.translate (G.origin j) q.1 ≠ q'.1) :
    ∀ s w, ((G.passSchedule S s w).map (fun pl => pl.position)).Nodup := by
  intro s w
  induction w generalizing s with
  | nil =>
      simp [Tile.Construction.Passes.Driver.Driver.passSchedule]
  | cons b w ih =>
      change ((G.stationSchedule S s b w.length ++
        G.passSchedule S (G.step s b) w).map
          (fun pl => pl.position)).Nodup
      rw [List.map_append, List.nodup_append]
      refine ⟨?_, ih (G.step s b), ?_⟩
      · have hloc := hlocal s b
        have ht := hloc.map (Position.translate_injective (G.origin w.length))
        simpa only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
            Tile.Construction.Passes.Driver.Driver.placed,
          List.map_map, Function.comp_def,
          Move.toPlacement_position, translateMove] using ht
      · intro x hx y hy he
        have hleft :
            ∃ u ∈ G.template s b,
              x = Position.translate (G.origin w.length) u.1 := by
          simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
              Tile.Construction.Passes.Driver.Driver.placed,
            List.map_map] at hx
          obtain ⟨u, hu, hx⟩ := List.mem_map.mp hx
          exact ⟨u, hu, by
            simpa only [Function.comp_def,
              Move.toPlacement_position, translateMove] using hx.symm⟩
        obtain ⟨pl, hpl, hpy⟩ := List.mem_map.mp hy
        obtain ⟨t, ht, u', hu', hplu⟩ :=
          (G.mem_passSchedule S (G.step s b) w pl).mp hpl
        have hright : y = Position.translate (G.origin t.2.2.length) u'.1 := by
          calc
            y = pl.position := hpy.symm
            _ = Position.translate (G.origin t.2.2.length) u'.1 := by
              rw [hplu]
              rfl
        obtain ⟨u, hu, hleft'⟩ := hleft
        have hlen := G.stations_length_lt (G.step s b) w t ht
        have hj : 1 ≤ w.length - t.2.2.length := by omega
        have hsum :
            t.2.2.length + (w.length - t.2.2.length) = w.length := by omega
        have hpos :
            Position.translate (G.origin (w.length - t.2.2.length)) u.1 =
              u'.1 := by
          apply Position.translate_injective (G.origin t.2.2.length)
          calc
            Position.translate (G.origin t.2.2.length)
                (Position.translate (G.origin (w.length - t.2.2.length)) u.1) =
              Position.translate (G.origin (t.2.2.length +
                (w.length - t.2.2.length))) u.1 :=
                (G.translate_origin_add _ _ _).symm
            _ = Position.translate (G.origin w.length) u.1 := by rw [hsum]
            _ = Position.translate (G.origin t.2.2.length) u'.1 :=
                hleft'.symm.trans (he.trans hright)
        exact (hseparated _ hj s b t.1 t.2.1 u hu u' hu') hpos

/-- All stations of a driver with universal separation write different cells,
without any entry-state satisfiability or run existence. -/
theorem pass_positions_nodup
    {d : ℕ} {A : Type} [DecidableEq A]
    (S : System d A) (G : Driver d A)
    (index : PortIndex d A) (O : G.Obligations S index) :
    ∀ s w, ((G.passSchedule S s w).map (fun pl => pl.position)).Nodup := by
  apply pass_positions_nodup_of_geometry S G
  · intro s b
    have h := O.nodup s b false (by intro hf; cases hf)
    exact (List.nodup_append.mp
      (show ((G.template s b).map Prod.fst ++
        ([G.exit s b false].map Prod.fst)).Nodup by
          simpa only [List.map_append] using h)).1
  · exact O.separated

end Tile.Construction.Reset.Nodup



end

-- source: Tile.Construction.Passes.Delay.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Delay.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (vec place Leg Lz hz)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube)

theorem natAbs_cast (d : ℤ) : ((d.natAbs : ℕ) : ℤ) = if 0 ≤ d then d else -d := by
  split <;> omega

/-- Axis interpolation stays in every box containing both endpoints. -/
theorem axisSegment_box {xlo xhi ylo yhi zlo zhi : ℤ} (a b q : Pt)
    (ha : InBox xlo xhi ylo yhi zlo zhi a) (hb : InBox xlo xhi ylo yhi zlo zhi b)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) :
    InBox xlo xhi ylo yhi zlo zhi q := by
  obtain ⟨ax, ay, az⟩ := a
  obtain ⟨bx, by', bz⟩ := b
  unfold Tile.Construction.Passes.Fan.StructuralGuide.axisSegment at hq
  unfold InBox at ha hb ⊢
  simp only at ha hb hq ⊢
  split_ifs at hq with h1 h2 <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq <;>
    simp only [List.mem_range] at hi <;> simp only <;>
    · have hc := natAbs_cast (bx - ax)
      have hc' := natAbs_cast (by' - ay)
      have hc'' := natAbs_cast (bz - az)
      have hi' : ((i : ℕ) : ℤ) < _ := Int.ofNat_lt.mpr hi
      simp only [bne_iff_ne, ne_eq] at *
      split_ifs at hc hc' hc'' ⊢ <;> push_cast at hi' ⊢ <;> omega

/-- A source polyline stays in every box containing its corners. -/
theorem polyline_box {xlo xhi ylo yhi zlo zhi : ℤ} :
    ∀ xs : List Pt, (∀ q ∈ xs, InBox xlo xhi ylo yhi zlo zhi q) →
      ∀ q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs,
          InBox xlo xhi ylo yhi zlo zhi q
  | [], _, q, hq => by simp [Tile.Construction.Passes.Fan.StructuralGuide.polyline] at hq
  | [a], h, q, hq => by
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline, List.mem_singleton] at hq
      subst q; exact h a (by simp)
  | a :: b :: rest, h, q, hq => by
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline, List.mem_cons,
          List.mem_append,
        or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · exact axisSegment_box a b q (h a (by simp)) (h b (by simp)) hs
      · exact polyline_box (b :: rest) (fun r hr => h r (List.mem_cons_of_mem a hr)) q
          (List.mem_of_mem_drop ht)

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

theorem tail_box (x : ℤ) (z1 : Bool) : ∀ q ∈ tailPoints x 0 z1, InBox x (x + 1) 2 8 0 5 q := by
  apply polyline_box
  cases z1 <;> simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
                  false_implies, implies_true, and_true, InBox, ite_true, ite_false,
                  Bool.false_eq_true] <;> omega

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

end Pieces

end Tile.Construction.Passes.Delay.Cube



end

end

-- source: Tile.Construction.Passes.Lift.CopyConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt Ent ents P3 parentC)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Chain.LiftOutBox (sx stations liftSt liftPass)

open Tile.Construction.Passes.Lift.PaintLiftGeom (tabOdd cellOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame)

noncomputable section

/-- Native placement preserves distinct source positions. -/
theorem placed_positions_nodup (f : NativeFrame) (ms :
    List Tile.Construction.Passes.Out.OutgoingSource.StringMove)
    (h : (ms.map Prod.fst).Nodup) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f ms).map Prod.fst).Nodup := by
  have hf : Function.Injective f.place := by
    intro u v h
    apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
    exact add_left_cancel h
  simpa only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,Function.comp_def] using
      h.map hf

end

end Tile.Construction.Passes.Lift.CopyConsistent



end

-- source: Tile.Construction.Passes.Delay.ReturnParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece)

open Tile.Construction.Passes.Lift.PaintChain (BondChain Bonds MoveMap)

noncomputable section

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile)

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

theorem prefixPiece_shift (μ : Mode) (p : Parity) (k : DKey) (x : Int) :
    prefixPiece μ p k x 0 =
      (prefixPiece μ p k 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp only [prefixPiece, List.length_map, List.length_finRange]
    exact prefixPoints_length x k
  · intro i hi hj
    have hbase : i < (prefixPoints 31 0 k).length := by
      simpa only [prefixPiece, List.length_map,
        List.length_finRange, prefixPoints_length x k] using hi
    have hpts := prefixPoints_shiftX 31 (x-31) k
    rw [show (31 : Int)+(x-31)=x by omega] at hpts
    simp only [prefixPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;>
        simp [point, hpts, shiftX, translateMove, pos,
          Position.translate_apply] <;> omega
    · exact prefixTile_eq μ p k x
        ⟨i, by simpa only [prefixPoints_length x k] using hbase⟩

theorem lowerPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    lowerPiece μ p k first x 0 =
      (lowerPiece μ p k first 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [lowerPiece, lowerPoints_length]
  · intro i hi hj
    have hbase : i < (lowerPoints 31 0 first).length := by
      simpa [lowerPiece, lowerPoints_length] using hi
    have hpts := lowerPoints_shiftX first 31 (x-31)
    rw [show (31 : Int)+(x-31)=x by omega] at hpts
    simp only [lowerPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;>
        simp [point, hpts, shiftX, translateMove, pos,
          Position.translate_apply] <;> omega
    · exact lowerTile_eq μ p k first x
        ⟨i, by simpa only [lowerPoints_length first x] using hbase⟩

theorem westPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) :
    westPiece μ p k x 0 =
      (westPiece μ p k 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [westPiece]
  · intro i hi hj
    simp only [westPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;> simp [translateMove, pos,
        Position.translate_apply] <;> ring
    · rfl

theorem segmentPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    segmentPiece μ p k first x 0 =
      (segmentPiece μ p k first 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  simp only [segmentPiece, List.map_append, List.map_singleton]
  rw [lowerPiece_shift, westPiece_shift]
  congr 1
  apply congrArg List.singleton
  apply Prod.ext
  · funext d
    fin_cases d <;> simp [translateMove, pos, Position.translate] <;> ring
  · rfl

end

end Tile.Construction.Passes.Delay.ReturnParents



end

-- source: Tile.Construction.Passes.Delay.ReturnConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece NativeFrame StringMove)

open Tile.Construction.Intake.DeliveryMoves (placed)

theorem translate_zero (q : Position 3) :
    Position.translate (pos 0 0 0) q = q := by
  funext d
  fin_cases d <;> simp [Position.translate_apply,pos]

theorem station_positions_eq (μ : Mode) (p : Parity) (s : DState)
    (first : Bool) (m : Nat) :
    (((Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).stationSchedule
      refDly first false m).map (fun pl => pl.position)) =
    ((segmentPiece μ p (keyOf s) first
      (-1 + 32 * ((m + 1 : Nat) : Int)) 0).map Prod.fst) := by
  have ho := Tile.Construction.Passes.Delay.Stage.route_origin μ p s m
  have hoff :
      pos ((-1 + 32 * ((m + 1 : Nat) : Int)) - 31) 0 0 =
        (Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).origin m := by
    rw [ho]
    funext d
    fin_cases d <;>
      simp [Tile.Construction.Passes.Delay.Stage.ofs, pos] <;> omega
  simp only [Driver.stationSchedule, Driver.placed, List.map_map,
    Function.comp_def, Move.toPlacement_position]
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift]
  rw [hoff]
  simp only [List.map_map,Function.comp_def,Tile.Construction.Passes.Delay.RouteDriver.routeDriver]

theorem scheduled_segments_positions (μ : Mode) (p : Parity)
    (s : DState) (L : Nat) :
    ∀ m : Nat, m ≤ L →
      (((Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).passSchedule
        refDly (decide (m = L)) (List.replicate m false)).map
          (fun pl => pl.position)) =
      (((List.range m).reverse.flatMap fun i =>
        segmentPiece μ p (keyOf s) (decide (i + 1 = L))
          (-1 + 32 * ((i + 1 : Nat) : Int)) 0).map Prod.fst) := by
  intro m
  induction m with
  | zero =>
      intro hm
      simp [Driver.passSchedule]
  | succ m ih =>
      intro hm
      have hlt : m < L := by omega
      have hfalse : decide (m = L) = false := by
        simp [Nat.ne_of_lt hlt]
      have hstep :
          (Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).step
            (decide (m + 1 = L)) false = decide (m = L) := by
        simp [Tile.Construction.Passes.Delay.RouteDriver.routeDriver, hfalse]
      rw [List.replicate_succ]
      have hcons := Driver.passSchedule_cons
        (D := Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s) refDly
        (decide (m+1=L)) false (List.replicate m false)
      rw [hcons, List.map_append, List.length_replicate, hstep,
        List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatMap_cons, List.map_append]
      rw [station_positions_eq μ p s (decide (m + 1 = L)) m]
      rw [ih (by omega)]

theorem segs_nodup (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (L : Nat) :
    ((segs μ p (keyOf s) L).map Prod.fst).Nodup := by
  have O := Tile.Construction.Passes.Delay.RouteDriver.route_obligations
    refDly refDly_tileSet refDly_pos μ p s hs
  have h := Tile.Construction.Reset.Nodup.pass_positions_nodup
    refDly (Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s)
      (canonicalIndex refDly.tileSet) O true (List.replicate L false)
  have heq :
      (((Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).passSchedule
        refDly true (List.replicate L false)).map
          (fun pl => pl.position)) =
      ((segs μ p (keyOf s) L).map Prod.fst) := by
    simpa [segs] using
      (scheduled_segments_positions μ p s L L (Nat.le_refl L))
  rw [heq] at h
  exact h

theorem segment_member_bounds (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (i : Nat) (q : Position 3)
    (hq : q ∈
      (segmentPiece μ p k first
        (-1 + 32 * ((i + 1 : Nat) : Int)) 0).map Prod.fst) :
    (32 * (i : Int) - 1 ≤ q 0 ∧ q 0 ≤ 32 * (i : Int) + 32) ∧
    (q 0 ≤ 32 * (i : Int) → q 2 = 5) ∧
    (32 * (i : Int) + 31 ≤ q 0 → q 2 ≠ 5) := by
  have hoff :
      pos ((-1 + 32 * ((i + 1 : Nat) : Int)) - 31) 0 0 =
        pos (32 * (i : Int)) 0 0 := by
    funext d
    fin_cases d <;> simp [pos] <;> omega
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift, hoff] at hq
  simp only [List.map_map, Function.comp_def] at hq
  obtain ⟨v, hv, hqv⟩ := List.mem_map.mp hq
  have hb : v.1 ∈ segmentPositions first := by
    have hp :
        v.1 ∈ ((segmentPiece μ p k first 31 0).map Prod.fst) :=
      List.mem_map_of_mem hv
    simpa only [segmentPiece_positions] using hp
  obtain ⟨hlo, hhi, hlow, hhigh⟩ :=
    Tile.Construction.Passes.Delay.RouteDriver.segment_boundary_bounds first v.1 hb
  have hx : q 0 = 32 * (i : Int) + v.1 0 := by
    rw [← hqv]
    simp [translateMove, Position.translate_apply, pos]
  have hz : q 2 = v.1 2 := by
    rw [← hqv]
    simp [translateMove, Position.translate_apply, pos]
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
  · intro h
    exact hz.trans (hlow (by omega))
  · intro h he
    exact (hhigh (by omega)) (by omega)

theorem fork_avoids_segs (μ : Mode) (p : Parity) (k : DKey)
    (L : Nat) :
    pos (-1 + 32 * (L : Int)) 8 5 ∉
      ((segs μ p k L).map Prod.fst) := by
  intro h
  obtain ⟨v, hv, hveq⟩ := List.mem_map.mp h
  obtain ⟨i, hi, hvi⟩ := List.mem_flatMap.mp hv
  have hiL : i < L := List.mem_range.mp (by simpa using hi)
  have hb := segment_member_bounds μ p k (decide (i + 1 = L))
    i v.1 (List.mem_map_of_mem hvi)
  have hx : v.1 0 = -1 + 32 * (L : Int) := by
    rw [hveq]
    rfl
  have hz : v.1 2 = 5 := by
    rw [hveq]
    rfl
  by_cases hlast : i + 1 = L
  · exact (hb.2.2 (by omega)) hz
  · have hbefore : i + 1 < L := by omega
    have hupper := hb.1.2
    omega

theorem fork_avoids_head (L : Nat) :
    pos (-1 + 32 * (L : Int)) 8 5 ∉ headGeom := by
  intro h
  cases L with
  | zero =>
      have h' : pos (-1) 8 5 ∈ headGeom := by simpa using h
      exact Tile.Construction.Passes.Delay.HeadGeometry.head_parent_fresh
        (List.mem_append.mpr (Or.inl h'))
  | succ n =>
      have hh := (Tile.Construction.Passes.Delay.StageBoxes.head_rect
        (pos (-1 + 32 * ((n + 1 : Nat) : Int)) 8 5) h).2.1
      change -1 + 32 * ((n+1 : Nat) : Int) ≤ 1 at hh
      omega

theorem segs_avoid_head (μ : Mode) (p : Parity) (k : DKey)
    (L : Nat) :
    ∀ q ∈ ((segs μ p k L).map Prod.fst),
      ∀ r ∈ headGeom, q ≠ r := by
  intro q hq r hr heq
  obtain ⟨v, hv, hvq⟩ := List.mem_map.mp hq
  obtain ⟨i, hi, hvi⟩ := List.mem_flatMap.mp hv
  have hiL : i < L := List.mem_range.mp (by simpa using hi)
  by_cases iz : i = 0
  · subst i
    have hzero :
        (-1 + 32 * (((0 : Nat) + 1 : Nat) : Int)) = 31 := by norm_num
    simp only [hzero] at hvi
    have hs :
        v.1 ∈ segmentPositions (decide ((0 : Nat) + 1 = L)) := by
      have hm : v.1 ∈ (segmentPiece μ p k (decide ((0 : Nat)+1=L)) 31 0).map Prod.fst :=
        List.mem_map_of_mem hvi
      simpa only [segmentPiece_positions] using hm
    have hapart := Tile.Construction.Passes.Delay.StageBoxes.segment_same_head_apart
      (decide ((0 : Nat) + 1 = L)) 0 (Or.inl rfl)
      v.1 hs r hr
    apply hapart
    have hvr : v.1 = r := hvq.trans heq
    simpa only [mul_zero,translate_zero] using hvr
  · have hi1 : 1 ≤ i := by omega
    have hb := segment_member_bounds μ p k (decide (i + 1 = L))
      i v.1 (List.mem_map_of_mem hvi)
    have hh : r 0 ≤ 1 := (Tile.Construction.Passes.Delay.StageBoxes.head_rect r hr).2.1
    have hvr : v.1 = r := hvq.trans heq
    rw [hvr] at hb
    omega

theorem returnCore_nodup (μ : Mode) (p : Parity)
    (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L : Nat) :
    ((returnCore μ p (keyOf s) L).map Prod.fst).Nodup := by
  have hseg := segs_nodup μ p s hs L
  have hhead : headGeom.Nodup :=
    (List.nodup_append.mp Tile.Construction.Passes.Delay.HeadGeometry.head_exit_nodup).1
  have hsh :
      (((segs μ p (keyOf s) L).map Prod.fst) ++ headGeom).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hseg, hhead, ?_⟩
    intro q hq r hr heq
    exact segs_avoid_head μ p (keyOf s) L q hq r hr heq
  have hf :
      pos (-1 + 32 * (L : Int)) 8 5 ∉
        ((segs μ p (keyOf s) L).map Prod.fst) ++ headGeom := by
    simp only [List.mem_append, not_or]
    exact ⟨fork_avoids_segs μ p (keyOf s) L, fork_avoids_head L⟩
  have hcore := List.nodup_cons.mpr ⟨hf, hsh⟩
  unfold returnCore
  simpa only [List.singleton_append, List.map_cons, List.map_append,
    List.map_nil, headPiece_positions,List.cons_append,List.nil_append] using hcore

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

theorem prefix_position_form
    (μ : Mode) (p : Parity) (s : DState)
    (L : Nat) (a : Position 3)
    (ha : a ∈ (idlePre μ p s L).map Prod.fst) :
    ∃ u ∈ serialPrefixPositions (keyOf s),
      a = Position.translate (preOffset L) u := by
  change a ∈
    (prefixPiece μ p (keyOf s) (-1 + 32 * (L : Int)) 0).map Prod.fst at ha
  rw [Tile.Construction.Passes.Delay.ReturnParents.prefixPiece_shift] at ha
  simp only [List.map_map, Function.comp_def, translateMove] at ha
  obtain ⟨v, hv, hav⟩ := List.mem_map.mp ha
  have hu : v.1 ∈ serialPrefixPositions (keyOf s) := by
    have h : v.1 ∈
        (prefixPiece μ p (keyOf s) 31 0).map Prod.fst :=
      List.mem_map_of_mem hv
    simpa only [prefixPiece_positions] using h
  refine ⟨v.1, hu, ?_⟩
  have he : (-1 + 32 * (L : Int)) - 31 =
      32 * ((L : Int) - 1) := by omega
  simpa only [preOffset, he] using hav.symm

theorem idlePre_positions_nodup
    (μ : Mode) (p : Parity) (s : DState) (L : Nat) :
    ((idlePre μ p s L).map Prod.fst).Nodup := by
  have he : (-1 + 32 * (L : Int)) - 31 =
      32 * ((L : Int) - 1) := by omega
  have h := (Tile.Construction.Passes.Delay.PrefixIndexed.source_nodup μ p s).map
    (Position.translate_injective (preOffset L))
  change
    ((prefixPiece μ p (keyOf s) (-1 + 32 * (L : Int)) 0).map
      Prod.fst).Nodup
  rw [Tile.Construction.Passes.Delay.ReturnParents.prefixPiece_shift]
  simpa only [List.map_map, Function.comp_def, translateMove,
    preOffset, he] using h

theorem segment_position_form
    (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (i : Nat) (b : Position 3)
    (hb : b ∈
      (segmentPiece μ p k first
        (-1 + 32 * ((i + 1 : Nat) : Int)) 0).map Prod.fst) :
    ∃ v ∈ segmentPositions first,
      b = Position.translate (segOffset i) v := by
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift] at hb
  simp only [List.map_map, Function.comp_def, translateMove] at hb
  obtain ⟨mv, hmv, hmb⟩ := List.mem_map.mp hb
  have hv : mv.1 ∈ segmentPositions first := by
    have hp : mv.1 ∈
        (segmentPiece μ p k first 31 0).map Prod.fst :=
      List.mem_map_of_mem hmv
    simpa only [segmentPiece_positions] using hp
  refine ⟨mv.1, hv, ?_⟩
  have he : (-1 + 32 * ((i + 1 : Nat) : Int)) - 31 =
      32 * (i : Int) := by omega
  simpa only [segOffset, he] using hmb.symm

theorem idlePre_avoids_fork
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L : Nat) :
    ∀ a ∈ (idlePre μ p s L).map Prod.fst,
      a ≠ pos (-1 + 32 * (L : Int)) 8 5 := by
  intro a ha heq
  obtain ⟨u, hu, hau⟩ := prefix_position_form μ p s L a ha
  have hf :
      Position.translate (preOffset L) (pos 31 8 5) =
        pos (-1 + 32 * (L : Int)) 8 5 := by
    funext d
    fin_cases d <;>
      simp [preOffset, Position.translate_apply, pos] <;> omega
  have hueq : u = pos 31 8 5 := by
    apply Position.translate_injective (preOffset L)
    calc
      Position.translate (preOffset L) u = a := hau.symm
      _ = pos (-1 + 32 * (L : Int)) 8 5 := heq
      _ = Position.translate (preOffset L) (pos 31 8 5) := hf.symm
  have hmem : u ∈
      (prefixPiece μ p (keyOf s) 31 0).map Prod.fst := by
    simpa only [prefixPiece_positions] using hu
  exact (Tile.Construction.Passes.Delay.ContinuingIndexed.prefix_position_avoids
    μ p s hs 5) (hueq ▸ hmem)

theorem idlePre_avoids_segs
    (μ : Mode) (p : Parity) (s : DState) (L : Nat) :
    ∀ a ∈ (idlePre μ p s L).map Prod.fst,
    ∀ b ∈ (segs μ p (keyOf s) L).map Prod.fst, a ≠ b := by
  intro a ha b hb heq
  obtain ⟨u, hu, hau⟩ := prefix_position_form μ p s L a ha
  obtain ⟨mv, hmv, hmb⟩ := List.mem_map.mp hb
  have hflat : mv ∈ (List.range L).reverse.flatMap (fun i =>
      segmentPiece μ p (keyOf s) (decide (i + 1 = L))
        (-1 + 32 * ((i + 1 : Nat) : Int)) 0) := hmv
  obtain ⟨i, hi, hmi⟩ := List.mem_flatMap.mp hflat
  have hiL : i < L := by
    have hi' : i ∈ List.range L := by simpa using hi
    exact List.mem_range.mp hi'
  have hbseg :
      b ∈ (segmentPiece μ p (keyOf s) (decide (i + 1 = L))
        (-1 + 32 * ((i + 1 : Nat) : Int)) 0).map Prod.fst :=
    List.mem_map.mpr ⟨mv, hmi, hmb⟩
  obtain ⟨v, hv, hbv⟩ :=
    segment_position_form μ p (keyOf s) (decide (i + 1 = L))
      i b hbseg
  by_cases htop : i + 1 = L
  · have hshift : segOffset i = preOffset L := by
      funext d
      fin_cases d <;> simp [segOffset, preOffset, pos] <;> omega
    have huv : u = v := by
      apply Position.translate_injective (preOffset L)
      calc
        Position.translate (preOffset L) u = a := hau.symm
        _ = b := heq
        _ = Position.translate (preOffset L) v := by
          simpa only [hshift] using hbv
    have hcontact :=
      Tile.Construction.Passes.Delay.StagePrefixContacts.boundary_segment_apart
        (serialPrefixPositions (keyOf s))
        (Tile.Construction.Passes.Delay.StagePrefixBoundary.serial_boundary (keyOf s))
        (decide (i + 1 = L)) 0 0
        (Or.inl rfl) (Or.inr (Or.inl rfl))
        (by intro _ hn; omega)
        u hu v hv
    have hcanonical : u ≠ v := by
      simpa only [mul_zero,translate_zero] using hcontact
    exact hcanonical huv
  · have hbefore : i + 1 < L := by omega
    have hleft :=
      (Tile.Construction.Passes.Delay.StagePrefixBoundary.serial_boundary (keyOf s)
        u hu).1
    have hright := (segment_member_bounds
      μ p (keyOf s) (decide (i + 1 = L)) i b hbseg).1.2
    have hax : a 0 = 32 * ((L : Int) - 1) + u 0 := by
      rw [hau]
      simp [preOffset, Position.translate_apply, pos]
    have hxeq := congrFun heq (0 : Fin 3)
    omega

theorem head_y8_above_tail :
    ∀ r ∈ headGeom, r 1 = 8 → 6 ≤ r 2 := by
  decide

theorem idle_prefix_yz (phase : Nat) :
    ∀ u ∈ serialPrefixPositions (.idle phase),
      u 1 ≤ 8 ∧ u 2 ≤ 5 := by
  intro u hu
  change u ∈
    (List.finRange (tailPoints 31 0 false).length).map
      (fun i => pointPosition (point (tailPoints 31 0 false) i)) at hu
  obtain ⟨i, _hi, rfl⟩ := List.mem_map.mp hu
  have hpoint : point (tailPoints 31 0 false) i ∈
      tailPoints 31 0 false :=
    List.getElem_mem i.isLt
  have hb := Tile.Construction.Passes.Delay.Cube.tail_box 31 false _ hpoint
  rcases hb with ⟨_, _, _, hy, _, hz⟩
  exact ⟨hy, hz⟩

theorem idlePre_avoids_head
    (μ : Mode) (p : Parity) (s : DState)
    (phase : Nat) (hk : keyOf s = .idle phase)
    (L : Nat) :
    ∀ a ∈ (idlePre μ p s L).map Prod.fst,
    ∀ r ∈ headGeom, a ≠ r := by
  intro a ha r hr heq
  obtain ⟨u, hu, hau⟩ := prefix_position_form μ p s L a ha
  cases L with
  | zero =>
      have hlow : u 1 ≤ 8 ∧ u 2 ≤ 5 := by
        rw [hk] at hu
        exact idle_prefix_yz phase u hu
      have hhead := Tile.Construction.Passes.Delay.StageBoxes.head_rect r hr
      have hylow : 8 ≤ r 1 := hhead.2.2.1
      have hlevel : r 1 = 8 := by
        have hy := congrFun (hau.symm.trans heq) (1 : Fin 3)
        simp [preOffset, Position.translate_apply, pos] at hy
        omega
      have hz := congrFun (hau.symm.trans heq) (2 : Fin 3)
      simp [preOffset, Position.translate_apply, pos] at hz
      have habove := head_y8_above_tail r hr hlevel
      omega
  | succ m =>
      have hnonneg : 0 ≤ ((m + 1 : Nat) : Int) - 1 := by omega
      have hapart :=
        Tile.Construction.Passes.Delay.StagePrefixContacts.boundary_head_apart
          (serialPrefixPositions (keyOf s))
          (Tile.Construction.Passes.Delay.StagePrefixBoundary.serial_boundary (keyOf s))
          (((m + 1 : Nat) : Int) - 1) 0 hnonneg
          u hu r hr
      apply hapart
      simpa only [preOffset, mul_zero] using hau.symm.trans heq

theorem idlePre_avoids_returnCore
    (μ : Mode) (p : Parity) (s : DState)
    (phase : Nat) (hk : keyOf s = .idle phase)
    (L : Nat) :
    ∀ a ∈ (idlePre μ p s L).map Prod.fst,
    ∀ b ∈ (returnCore μ p (keyOf s) L).map Prod.fst,
      a ≠ b := by
  have hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true := by
    rw [hk]
    rfl
  intro a ha b hb
  simp only [returnCore, List.map_append, List.map_cons,
    List.map_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false,or_assoc] at hb
  rcases hb with hf | hrest
  · subst b
    exact idlePre_avoids_fork μ p s hs L a ha
  · rcases hrest with hseg | hhead
    · exact idlePre_avoids_segs μ p s L a ha b hseg
    · exact idlePre_avoids_head μ p s phase hk L a ha b hhead

theorem delayIdle_original_moves_eq
    (run : DelayRun) (phase : Nat)
    (hkey : run.key = .idle phase) (j : Fin 4) :
    (SourcePiece.delayIdle run phase hkey).moves j =
      ((idlePre run.mode run.parity run.finalState
          run.word.bits.length ++
        returnCore run.mode run.parity (keyOf run.finalState)
          run.word.bits.length).map fun m =>
            (m.1, Tile.Construction.Passes.Out.OutgoingSource.delayTile j m.2)) := by
  have hk : keyOf run.finalState = .idle phase := hkey
  rw [hk]
  simp only [SourcePiece.moves, idlePre, returnCore, segs,
    continuingPiece, zero_sub, zero_add, List.append_assoc,
    List.map_append]
  simp only [hk]

theorem delayIdle_placed_positions_nodup_proof (run : DelayRun)
    (phase : Nat) (hkey : run.key = .idle phase)
    (f : NativeFrame) :
    ((placed f ((SourcePiece.delayIdle run phase hkey).moves f.turn)).map
      Prod.fst).Nodup := by
  have hk : keyOf run.finalState = .idle phase := hkey
  have hs : Tile.Construction.Passes.Delay.West.continuing
      (keyOf run.finalState) = true := by
    rw [hk]
    rfl
  let L := run.word.bits.length
  have hp :=
    idlePre_positions_nodup run.mode run.parity run.finalState L
  have hr :=
    returnCore_nodup run.mode run.parity run.finalState hs L
  have hsep :=
    idlePre_avoids_returnCore run.mode run.parity run.finalState
      phase hk L
  have hsource :
      (((idlePre run.mode run.parity run.finalState L ++
        returnCore run.mode run.parity (keyOf run.finalState) L).map
          Prod.fst)).Nodup := by
    rw [List.map_append]
    exact List.nodup_append.mpr ⟨hp, hr, hsep⟩
  have hraw :
      (((SourcePiece.delayIdle run phase hkey).moves f.turn).map
        Prod.fst).Nodup := by
    rw [delayIdle_original_moves_eq run phase hkey f.turn]
    simpa only [List.map_map, Function.comp_def] using hsource
  exact Tile.Construction.Passes.Lift.CopyConsistent.placed_positions_nodup f _ hraw

end Tile.Construction.Passes.Delay.ReturnConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.ReturnConsistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.StructuralRouteContinuation in
open Tile.Construction.Passes.Delay.SegmentGeometry in
open Tile.Construction.Passes.Delay.StageGeometry in
open Tile.Construction.Passes.Driver in
open Tile.Construction.Passes.Delay.Stage.J in
open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece NativeFrame StringMove) in
open Tile.Construction.Intake.DeliveryMoves (placed) in
open Tile.Construction.Passes.Delay.StructuralRoutePrefix in
open Tile.Construction.Passes.Delay.StageGeometry in
open Tile.Construction.Passes.Delay.StructuralRouteGeometry in
theorem solution :
    ∀ (run : DelayRun)
    (phase : Nat) (hkey : run.key = .idle phase)
    (f : NativeFrame),
    ((placed f ((SourcePiece.delayIdle run phase hkey).moves f.turn)).map
      Prod.fst).Nodup :=
  @Tile.Construction.Passes.Delay.ReturnConsistent.delayIdle_placed_positions_nodup_proof
end
