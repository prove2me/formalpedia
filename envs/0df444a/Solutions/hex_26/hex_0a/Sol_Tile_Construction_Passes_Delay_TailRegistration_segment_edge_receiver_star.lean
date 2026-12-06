-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.TailRegistration.segment_edge_receiver_star
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:14:50.109371+00:00
-- url     : https://prove2.me/submissions/5bd7e199-6dd3-4b03-a1a6-c5c422293f7a

import Definitions.hex_63.hex_82.Def_Tile_Construction_Passes_Delay_SerialClassifier
import Theorems.hex_e3.hex_d1.Thm_Tile_Construction_Passes_Delay_TailRegistration_star_retained_fibre

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

end Tile.Construction.Passes.Delay.SegmentIndexed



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

end Tile.Construction.Passes.Delay.SegmentConsumer



end

-- source: Tile.Construction.Passes.Delay.TailRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TailRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

open Tile.Construction.Prefix.EvenSourceLabels

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem lower_faces_retained (mu : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x y : Int)
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints x y first).length)
    (e : Direction 3) (g : Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile mu p k first
        x y i e=some g) :
    RetainedQuery g := by
  obtain hin | hout | hlast := Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases
    _ _ _ _ _ i e g hf
  · obtain ⟨_,hg⟩:=hin
    split_ifs at hg <;> subst g <;> trivial
  · obtain ⟨_,_,rfl⟩:=hout
    trivial
  · obtain ⟨_,hg⟩:=hlast
    obtain ⟨_,rfl⟩:=Prod.mk.inj (Option.some.inj hg)
    trivial

/-- Every occupied face of an original lower/west/fork segment is a
retained route or west label. This is a source constructor projection. -/
theorem segment_faces_retained (mu : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) (hn : n<78) (e : Direction 3) (g : Label)
    (hf : (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove mu p s first final n).2 e=some
        g) :
    RetainedQuery g := by
  by_cases hl : n<(Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints 31 0
      first).length
  · rw [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove_lower mu p s first final ⟨n,hl⟩]
      at hf
    exact lower_faces_retained mu p (keyOf s) first 31 0 ⟨n,hl⟩ e g hf
  · have hn47 : 47≤n := by have h:=Tile.Construction.Passes.Delay.SegmentGeometry.lower_length first; omega
    by_cases hw : n<77
    · let i : Fin 30:=⟨n-47,by omega⟩
      have he : n=47+i.val := by dsimp [i]; omega
      rw [he,Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove_west mu p s first final i]
          at hf
      change (Tile.Construction.Passes.Delay.West.westTile mu p (keyOf s) i e).map Label.west=some g
          at hf
      obtain ⟨w,_,rfl⟩:=Option.map_eq_some_iff.mp hf
      trivial
    · have hn77 : n=77 := by omega
      subst n
      rw [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove_fork] at hf
      change Tile.Construction.Passes.Delay.StructuralRouteContinuation.middleForkTile mu p
          (keyOf s) e=some g at hf
      unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.middleForkTile at hf
      split_ifs at hf <;> simp only [Option.some.injEq] at hf
      all_goals first | (subst g; trivial) | contradiction

theorem star_singleton_of_native (g : Label) (hg : RetainedQuery g)
    (r : Fin 4) (e : Direction 3) (u : PhysicalTile 3 Label)
    (native : Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some g)={u}) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=
      {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r u} := by
  ext t
  rw [star_retained_fibre g hg r e t,native]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨v,rfl,rfl⟩
    rfl
  · intro h
    exact ⟨u,rfl,h.symm⟩

/-- Whole-U* full-child receiver for every original segment ordinal,
including its selected next-segment/head join. -/
theorem segment_edge_receiver_star_proof (mu : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s)=true)
    (first final : Bool) (n : Nat) (hn : n<78) (r : Fin 4) :
    ∃g : Label,
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove mu p s first final n).2
        (Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput first final n)=some g ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r
          (Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput first final n).opposite)
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=
        {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
          (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove mu p s first
              final (n+1)).2} := by
  obtain ⟨g,hf,he⟩:=Tile.Construction.Passes.Delay.SegmentConsumer.source_edge_receiver mu p s hs
      first final n hn
  exact ⟨g,hf,star_singleton_of_native g
    (segment_faces_retained mu p s first final n hn _ g hf) r _ _ he⟩

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Simulation Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingPassWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end Tile.Construction.Passes.Delay.TailRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.TailRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Prefix.EvenSourceLabels in
theorem solution :
    ∀ (mu : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s)=true)
    (first final : Bool) (n : Nat) (hn : n<78) (r : Fin 4),
    ∃g : Label,
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove mu p s first final n).2
        (Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput first final n)=some g ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r
          (Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput first final n).opposite)
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=
        {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
          (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove mu p s first
              final (n+1)).2} :=
  @Tile.Construction.Passes.Delay.TailRegistration.segment_edge_receiver_star_proof
end
