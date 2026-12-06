-- Prove2me | solution 1 for Tile.Construction.Prefix.StoreComposition.store_routeOK
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:33:41.654637+00:00
-- url     : https://prove2.me/submissions/a029c3e1-0f05-49af-9b2b-99c132e0cc82

import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Definitions.hex_f4.hex_3f.Def_Tile_Construction_Prefix_StoreSchedule
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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

-- source: Tile.Construction.Prefix.ResetReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ResetReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.PrefixStructuralReader (Label GuidePort)

open Tile.Construction.Prefix.Backwrite

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.WorkingReset (resetEntry headTile)

open Tile.Construction.Prefix.Return (ym)

/-- Each constructor is a real rawStorePiece role, before any shift. -/
theorem rawStoreRole_mem (r : StorePathRole) :
    rawStoreRoleCell r ∈ Tile.Construction.Prefix.Store.rawStorePiece true r.1.1 r.1.2 := by
  obtain ⟨sb,a⟩ := r
  cases a with
  | inl a =>
      cases a <;> simp [Tile.Construction.Prefix.Store.rawStorePiece, rawStoreRoleCell,
          storeInitialCell]
  | inr a =>
      cases a with
      | inl i =>
          unfold Tile.Construction.Prefix.Store.rawStorePiece
          apply List.mem_append_left
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨i, by simp, rfl⟩
      | inr a =>
          unfold Tile.Construction.Prefix.Store.rawStorePiece
          apply List.mem_append_right
          exact List.getElem_mem (storeTerminalIndex a).isLt

/-- Source membership preserves the store bridge insertion predicate. -/
theorem shiftedStoreRole_mem (r : ShiftedStoreRole) :
    shiftedStoreRoleCell r ∈ Tile.Construction.Prefix.StationShift.shiftedStorePiece true
      (storeRoleInput r).1 (storeRoleInput r).2 := by
  cases r with
  | inl r =>
      apply List.mem_flatMap.mpr
      refine ⟨rawStoreRoleCell r, rawStoreRole_mem r, ?_⟩
      cases hc : rawStoreRoleCell r with
      | mk q t =>
          dsimp only
          split_ifs <;> simp [shiftedStoreRoleCell, storeRoleInput, hc]
  | inr r =>
      apply List.mem_flatMap.mpr
      refine ⟨rawStoreRoleCell r.val, rawStoreRole_mem r.val, ?_⟩
      simp only [storeRoleInput, r.property, if_true, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inl rfl

end Tile.Construction.Prefix.ResetReceivers



end

-- source: Tile.Construction.Prefix.OddCoverage
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.Spelling

/-- Every raw odd store source occurrence has a semantic role with the same
state/input and the same position and physical tile. -/
theorem rawStore_source_role (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Tile.Construction.Prefix.Store.rawStorePiece true s b) :
    ∃ a : StoreAtom (s,b), rawStoreRoleCell ⟨(s,b),a⟩ = (q,t) := by
  unfold Tile.Construction.Prefix.Store.rawStorePiece at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · simp only [if_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((h | h) | (h | h))
      · exact ⟨.inl .start, h.symm⟩
      · exact ⟨.inl .second, h.symm⟩
      · exact ⟨.inl .bridgeStart, h.symm⟩
      · exact ⟨.inl .northCorner, h.symm⟩
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      exact ⟨.inr (.inl i),he⟩
  · simp only [if_true, Tile.Construction.Prefix.Store.oddTerminal,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    · exact ⟨.inr (.inr .topDrop),h.symm⟩
    · exact ⟨.inr (.inr .lowerTurn),h.symm⟩
    · exact ⟨.inr (.inr .eastZero),h.symm⟩
    · exact ⟨.inr (.inr .eastOne),h.symm⟩
    · exact ⟨.inr (.inr .eastDrop),h.symm⟩
    · exact ⟨.inr (.inr .returnPort),h.symm⟩

end Tile.Construction.Prefix.OddCoverage



end

-- source: Tile.Construction.Prefix.StoreRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

theorem wrap_noStoreInput (s : State) (t : PhysicalTile 3 Label)
    (h : NoStoreInput t) : NoStoreInput (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, storeKey] using h e
  · exact h e

theorem returnTile_noStoreInput (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoStoreInput (shiftedReturnTile true s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturnTile_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoStoreInput t) :
    NoStoreInput (nativeReturnTile true s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noStoreInput s t h e

theorem shiftedReturn_source_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoStoreInput (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noStoreInput
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact returnTile_noStoreInput s b i
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact returnTile_noStoreInput s b i

theorem nativeLoTile_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoStoreInput t) :
    NoStoreInput (nativeLoTile true s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noStoreInput s t h e

theorem shiftedLo_source_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoStoreInput (nativeLoTile true s b q t) := by
  apply nativeLoTile_noStoreInput
  simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro e
  simp only [tile2]
  split_ifs <;> rfl

theorem double_noStoreInput (s : State) (b : Bool) (i : Fin 30) :
    NoStoreInput (doubleTile true s b i) := by
  intro e
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem marker_noStoreInput (s : State) (i : Fin 90) :
    NoStoreInput (markerTile true s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noStoreInput (i : Fin 534) :
    NoStoreInput (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro e
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noStoreInput (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoStoreInput (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noStoreInput (s : State) (b : Bool) :
    NoStoreInput (forkTile true s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

theorem native_source_cases (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ StoreOccurrence s b q t ∨ NoStoreInput t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.mem_map.mp h))
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noStoreInput s b i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noStoreInput s b q0 t0 hm
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noStoreInput s b q0 t0 hm

theorem station_source_cases (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ StoreOccurrence s b q t ∨ NoStoreInput t := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases s b q t h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noStoreInput (step s b).2 i
    · simp at h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noStoreInput i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noStoreInput s b _ i
  · right; right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noStoreInput s b

theorem reader_xp_noStoreInput (s : State) (b : Bool) (r : Role) :
    (readerTile true s b r xp).bind storeKey=none := by
  cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,storeKey,hs,xm,xp,ym,yp,zm,zp]

theorem wrap_key (s : State) (t : PhysicalTile 3 Label) (e : Direction 3) :
    (wrapNative s t e).bind storeKey=(t e).bind storeKey := by
  unfold wrapNative
  split_ifs
  · cases h : t e <;> simp [h,storeKey]
  · rfl

theorem initialPort_key (s : State) (b : Bool) (k : StoreInitialRole) :
    storeKey (initialPort s b k)=some (true,s,b,initialTag k) := by
  cases k <;> unfold initialPort <;> split_ifs <;> rfl

theorem native_input_key (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (e : Direction 3) (v : Parity × State × Bool × StoreTag)
    (h : (nativeStoreTile true s b q t e).bind storeKey=some v) :
    (t e).bind storeKey=some v := by
  unfold nativeStoreTile at h
  split_ifs at h
  · simp at h
  · simp [storeKey] at h
  · simpa only [wrap_key] using h

theorem shifted_initial_key (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (k : StoreInitialRole)
    (h : (shiftedStoreTile true s' b' q t (initialFace k)).bind storeKey =
      some (true,s,b,initialTag k)) :
    (t (initialFace k)).bind storeKey=some (true,s,b,initialTag k) := by
  unfold shiftedStoreTile at h
  split_ifs at h
  · cases k <;> simp [storeKey,initialTag] at h
  · cases k <;> simp [storeKey,initialTag] at h
  · exact h

theorem raw_initial_role (s s' : State) (b b' : Bool) (k : StoreInitialRole)
    (a : StoreAtom (s',b'))
    (h : (((rawStoreRoleCell ⟨(s',b'),a⟩).2) (initialFace k)).bind storeKey =
      some (true,s,b,initialTag k)) :
    s'=s ∧ b'=b ∧ a=Sum.inl k := by
  cases a with
  | inl a =>
    cases k <;> cases a <;>
      simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,bridgeStartTile,
        northCornerTile,tile2,storeKey,transition,initialFace,initialTag,xp,xm,ym,yp,zm,zp] at h
    all_goals exact ⟨h.1,h.2,rfl⟩
  | inr a =>
    cases a with
    | inl i =>
      cases k <;> simp [rawStoreRoleCell,northRunTile,tile2,storeKey,initialFace,
        initialTag,xp,xm,ym,yp,zm,zp] at h
    | inr a =>
      cases k <;> cases a <;>
        simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,oddTerminal,
          tile2,storeKey,transition,initialFace,initialTag,xp,xm,ym,yp,zm,zp] at h

theorem normal_initial_unique (s s' : State) (b b' : Bool) (k : StoreInitialRole)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b')
    (hk : (t (initialFace k)).bind storeKey=some (true,s,b,initialTag k)) :
    nativeStoreTile true s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile true s' b' q t) = (initialCell s b k).2 := by
  obtain ⟨a,ha⟩ := rawStore_source_role s' b' q t hr
  have hh : (((rawStoreRoleCell ⟨(s',b'),a⟩).2) (initialFace k)).bind storeKey =
      some (true,s,b,initialTag k) := by rw [ha]; exact hk
  obtain ⟨hs,hb,hrole⟩ := raw_initial_role s s' b b' k a hh
  subst s'; subst b'; subst a
  have hq := congrArg Prod.fst ha
  have ht := congrArg Prod.snd ha
  change (storeInitialCell (s,b) k).1=q at hq
  change (storeInitialCell (s,b) k).2=t at ht
  subst q; subst t
  rfl

theorem store_initial_unique (s s' : State) (b b' : Bool) (k : StoreInitialRole)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t (initialFace k)=some (initialPort s b k)) : t=(initialCell s b k).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,initialPort_key] at hk
  have hk1 := native_input_key s' b' q1 t1 (initialFace k) _ hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      cases k <;> simp [storeBridge,tile2,initialFace,xp,ym,yp,zm] at hk1
    · cases hmap
      exact normal_initial_unique s s' b b' k q0 t0 hraw
        (shifted_initial_key s s' b b' q0 t0 k hk1)
  · cases hmap
    exact normal_initial_unique s s' b b' k q0 t0 hraw
      (shifted_initial_key s s' b b' q0 t0 k hk1)

theorem reader_initial_noStoreInput (s : State) (b : Bool) (r : Role)
    (k : StoreInitialRole) : (readerTile true s b r (initialFace k)).bind storeKey=none := by
  cases k with
  | start | second => exact reader_xp_noStoreInput s b r
  | bridgeStart | northCorner =>
    cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
      simp [readerTile,rawTile,storeKey,initialFace,hs,xm,xp,ym,yp,zm,zp]

/-- Four source initial store receivers, with the actual shift and native
patch retained. All other station pieces are structurally excluded. -/
theorem station_initial_receiver_unique (s : State) (b : Bool) (k : StoreInitialRole)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t (initialFace k)=some (initialPort s b k)) : t=(initialCell s b k).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hr | hs | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    have h := reader_initial_noStoreInput s' b' r k
    rw [hf] at h
    simp [initialPort_key] at h
  · exact store_initial_unique s s' b b' k q t hs hf
  · have h := hn (initialFace k)
    rw [hf] at h
    simp [initialPort_key] at h

theorem sourceStartY_lt (b w : Bool) : sourceStartY b+1 < sourceStoreY w := by
  cases b <;> cases w <;> decide

/-- None of the four initial roles lies at the north-shift or native terminal
patch. This normalization is consumed by their source route geometry. -/
theorem initialCell_eq (s : State) (b : Bool) (k : StoreInitialRole) :
    initialCell s b k =
      ((storeInitialCell (s,b) k).1,wrapNative s (storeInitialCell (s,b) k).2) := by
  let q := (storeInitialCell (s,b) k).1
  let y := sourceStoreY (step s b).1
  have hqy : q 1=sourceStartY b := by cases k <;> rfl
  have hlt : q 1+1<y := by rw [hqy]; exact sourceStartY_lt b (step s b).1
  have hshift : northShift y q=q := by
    have hc : ¬ y ≤ q 1 := by omega
    ext i
    fin_cases i <;> simp [northShift,hc,pos]
  have hp0 : q ≠ pos (storeX true) y 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    change q 1=y at hy
    omega
  have hp1 : q ≠ pos (storeX true) (y-1) 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    change q 1=y-1 at hy
    omega
  have hn : q ≠ storeSite s b := by
    intro he
    have hx := congrArg (fun p : Position 3 => p 0) he
    cases k <;> simp [q,storeInitialCell,storeSite,storeX,pos] at hx
  change (northShift y q,nativeStoreTile true s b (northShift y q)
    (shiftedStoreTile true s b q (storeInitialCell (s,b) k).2)) = _
  rw [hshift]
  have hshiftTile : shiftedStoreTile true s b q (storeInitialCell (s,b) k).2 =
      (storeInitialCell (s,b) k).2 := by
    funext e
    change (if q=pos (storeX true) (y-1) 2 ∧ e=yp then _ else
      if q=pos (storeX true) y 2 ∧ e=ym then _ else _) = _
    simp [hp0,hp1]
  rw [hshiftTile]
  apply Prod.ext
  · rfl
  · funext e
    simp [nativeStoreTile,hn]

theorem initialCell_input (s : State) (b : Bool) (k : StoreInitialRole) :
    (initialCell s b k).2 (initialFace k)=some (initialPort s b k) := by
  rw [initialCell_eq]
  cases k <;> by_cases hs : hasTail s=true <;>
    simp [wrapNative,storeInitialCell,startTile,startSecondTile,bridgeStartTile,
      northCornerTile,tile2,initialFace,initialPort,initialRawPort,hs,xp,xm,yp,ym,zp,zm]

theorem initialCell_mem (s : State) (b : Bool) (k : StoreInitialRole) :
    (initialCell s b k).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(initialCell s b k).1,?_⟩
  have hrole := shiftedStoreRole_mem (Sum.inl (⟨(s,b),Sum.inl k⟩ : StorePathRole))
  have hmap : ((initialCell s b k).1,(initialCell s b k).2) ∈
      (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) := by
    refine List.mem_map.mpr ⟨_,hrole,?_⟩
    rfl
  simp only [stationPiece,nativePiece,List.mem_append]
  tauto

/-- Canonical full-station receiving fibres for all four store initial roles. -/
theorem station_initial_fibre (s : State) (b : Bool) (k : StoreInitialRole) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (initialFace k)
        (some (initialPort s b k)) =
      {(initialCell s b k).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_initial_receiver_unique s b k t ht hf
  · rintro rfl
    exact ⟨initialCell_mem s b k,initialCell_input s b k⟩

theorem northPort_key (s : State) (b : Bool) (i : Nat) :
    storeKey (northPort s b i)=some (true,s,b,.north i) := by
  by_cases hs : hasTail s=true <;> simp [northPort,hs,storeKey,transition]

theorem raw_north_role (s s' : State) (b b' : Bool)
    (i : Fin (northRunCount b (step s b).1)) (a : StoreAtom (s',b'))
    (h : ((rawStoreRoleCell ⟨(s',b'),a⟩).2 ym).bind storeKey =
      some (true,s,b,.north i.val)) :
    s'=s ∧ b'=b ∧ rawStoreRoleCell ⟨(s',b'),a⟩ =
      rawStoreRoleCell ⟨(s,b),Sum.inr (Sum.inl i)⟩ := by
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,storeKey,xp,xm,ym,yp,zm,zp] at h
  | inr a =>
    cases a with
    | inl j =>
      simp [rawStoreRoleCell,northRunTile,tile2,storeKey,transition,ym,yp] at h
      obtain ⟨hs,hb,hij⟩ := h
      subst s'; subst b'
      have hj : j=i := Fin.ext hij
      subst j
      exact ⟨rfl,rfl,rfl⟩
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,storeKey,transition,xp,xm,ym,yp,zm,zp] at h
      obtain ⟨hs,hb,hcount⟩ := h
      subst s'; subst b'
      have hi := i.isLt
      omega

theorem shifted_north_key (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (i : Nat)
    (h : (shiftedStoreTile true s' b' q t ym).bind storeKey=
      some (true,s,b,.north i)) :
    (t ym).bind storeKey=some (true,s,b,.north i) := by
  unfold shiftedStoreTile at h
  split_ifs at h
  · simp [storeKey] at h
  · simp [storeKey] at h
  · exact h

theorem normal_north_unique (s s' : State) (b b' : Bool)
    (i : Fin (northRunCount b (step s b).1))
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b')
    (hk : (t ym).bind storeKey=some (true,s,b,.north i.val)) :
    nativeStoreTile true s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile true s' b' q t) = (northCell s b i).2 := by
  obtain ⟨a,ha⟩ := rawStore_source_role s' b' q t hr
  have hh : ((rawStoreRoleCell ⟨(s',b'),a⟩).2 ym).bind storeKey =
      some (true,s,b,.north i.val) := by rw [ha]; exact hk
  obtain ⟨hs,hb,he⟩ := raw_north_role s s' b b' i a hh
  subst s'; subst b'
  rw [ha] at he
  cases he
  rfl

theorem store_north_unique (s s' : State) (b b' : Bool)
    (i : Fin (northRunCount b (step s b).1))
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t ym=some (northPort s b i.val)) : t=(northCell s b i).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,northPort_key] at hk
  have hk1 := native_input_key s' b' q1 t1 ym _ hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      simp [storeBridge,tile2,storeKey,ym,yp] at hk1
    · cases hmap
      exact normal_north_unique s s' b b' i q0 t0 hraw
        (shifted_north_key s s' b b' q0 t0 i.val hk1)
  · cases hmap
    exact normal_north_unique s s' b b' i q0 t0 hraw
      (shifted_north_key s s' b b' q0 t0 i.val hk1)

/-- Every northPath input in the original odd station stock is the matching
source north-run role, including its source shift and native wrapper. -/
theorem station_north_receiver_unique (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1))
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t ym=some (northPort s b i.val)) : t=(northCell s b i).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hr | hs | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
    simp only [Option.bind_some,northPort_key] at hk
    cases r <;> cases b' <;> by_cases htail : hasTail s'=true <;>
      simp [readerTile,rawTile,storeKey,htail,xm,xp,ym,yp,zm,zp] at hk
  · exact store_north_unique s s' b b' i q t hs hf
  · have h := hn ym
    rw [hf] at h
    simp [northPort_key] at h

/-- The dependent run length ends exactly one cell below the source crossing. -/
theorem northRun_height (b w : Bool) :
    sourceStartY b + (northRunCount b w : Int) + 1 = sourceStoreY w := by
  cases b <;> cases w <;> decide

theorem north_raw_below (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    sourceStartY b+1+(i.val : Int)<sourceStoreY (step s b).1 := by
  have hh := northRun_height b (step s b).1
  have hi := i.isLt
  omega

/-- North-run positions are below the shifted crossing, so their coordinates
are unchanged. Only the final output face is patched to the bridge. -/
theorem northCell_position (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    (northCell s b i).1=pos (storeX true) (sourceStartY b+1+(i.val : Int)) 2 := by
  have hi := north_raw_below s b i
  change northShift (sourceStoreY (step s b).1)
    (pos (storeX true) (sourceStartY b+1+(i.val : Int)) 2)=_
  ext a
  fin_cases a <;> simp [northShift,pos,not_le.mpr hi]

theorem northCell_input (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    (northCell s b i).2 ym=some (northPort s b i.val) := by
  let q := pos (storeX true) (sourceStartY b+1+(i.val : Int)) 2
  have hq : q ≠ pos (storeX true) (sourceStoreY (step s b).1) 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    change sourceStartY b+1+(i.val : Int)=sourceStoreY (step s b).1 at hy
    have hi := north_raw_below s b i
    omega
  have hface : ym ≠ xp ∧ ym ≠ zm ∧ ym ≠ yp := by decide
  change nativeStoreTile true s b (northShift (sourceStoreY (step s b).1) q)
    (shiftedStoreTile true s b q (northRunTile true s b i)) ym = _
  by_cases hs : hasTail s=true <;>
    simp [nativeStoreTile,wrapNative,shiftedStoreTile,hq,hface.1,hface.2.1,
      hface.2.2,northRunTile,tile2,northPort,hs]

theorem northCell_mem (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    (northCell s b i).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(northCell s b i).1,?_⟩
  have hrole := shiftedStoreRole_mem
    (Sum.inl (⟨(s,b),Sum.inr (Sum.inl i)⟩ : StorePathRole))
  have hmap : ((northCell s b i).1,(northCell s b i).2) ∈
      (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) := by
    refine List.mem_map.mpr ⟨_,hrole,?_⟩
    rfl
  simp only [stationPiece,nativePiece,List.mem_append]
  tauto

/-- Canonical full-station north-run input fibres retain the exact source
index and exclude the patched top terminal by the strict run bound. -/
theorem station_north_fibre (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre ym (some (northPort s b i.val)) =
      {(northCell s b i).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_north_receiver_unique s b i t ht hf
  · rintro rfl
    exact ⟨northCell_mem s b i,northCell_input s b i⟩

/-- All run faces are their source faces except the final north output,
which feeds the inserted bridge. Native terminal patches cannot reach this column. -/
theorem northCell_faces (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    (northCell s b i).2 = wrapNative s (fun e =>
      if e=ym then some (.north (.northPath (transition true s b) i.val))
      else if e=yp then
        some (.north (if i.val+1=northRunCount b (step s b).1
          then .bridge (transition true s b) 0 false
          else .northPath (transition true s b) (i.val+1)))
      else none) := by
  let q := pos (storeX true) (sourceStartY b+1+(i.val : Int)) 2
  let y := sourceStoreY (step s b).1
  have hi := north_raw_below s b i
  have hh := northRun_height b (step s b).1
  have hshift : northShift y q=q := by
    ext a
    fin_cases a <;> simp [northShift,q,y,pos,not_le.mpr hi]
  have hq0 : q ≠ pos (storeX true) y 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    change sourceStartY b+1+(i.val : Int)=y at hy
    dsimp [y] at hy
    omega
  have hq1 : q=pos (storeX true) (y-1) 2 ↔
      i.val+1=northRunCount b (step s b).1 := by
    constructor
    · intro he
      have hy := congrArg (fun p : Position 3 => p 1) he
      change sourceStartY b+1+(i.val : Int)=y-1 at hy
      dsimp [y] at hy
      omega
    · intro he
      have hy : sourceStartY b+1+(i.val : Int)=y-1 := by dsimp [y]; omega
      simp [q,hy]
  have hn : q ≠ storeSite s b := by
    intro he
    have hx := congrArg (fun p : Position 3 => p 0) he
    simp [q,storeSite,storeX,pos] at hx
  change nativeStoreTile true s b (northShift y q)
    (shiftedStoreTile true s b q (northRunTile true s b i)) = _
  rw [hshift]
  dsimp only [y] at hq0 hq1
  have hdirs : ym ≠ yp := by decide
  funext e
  by_cases hlast : i.val+1=northRunCount b (step s b).1 <;>
    by_cases he0 : e=ym <;> by_cases he1 : e=yp <;>
    by_cases hs : hasTail s=true <;>
    simp [nativeStoreTile,hn,wrapNative,shiftedStoreTile,hq0,hq1,hlast,hs,
      northRunTile,tile2,he0,he1,hdirs,Ne.symm hdirs]

theorem bridgePort_key (s : State) (b outgoing : Bool) :
    storeKey (bridgePort s b outgoing)=some (true,s,b,.shiftBridge outgoing) := by
  by_cases hs : hasTail s=true <;> simp [bridgePort,hs,storeKey,transition]

theorem raw_no_bridge (s s' : State) (b b' outgoing : Bool)
    (a : StoreAtom (s',b')) :
    ((rawStoreRoleCell ⟨(s',b'),a⟩).2 ym).bind storeKey ≠
      some (true,s,b,.shiftBridge outgoing) := by
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,storeKey,xp,xm,ym,yp,zm,zp]
  | inr a =>
    cases a with
    | inl i => simp [rawStoreRoleCell,northRunTile,tile2,storeKey,ym,yp]
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,storeKey,xp,xm,ym,yp,zm,zp]

theorem normal_no_bridgeInput (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b') :
    (shiftedStoreTile true s' b' q t ym).bind storeKey ≠
      some (true,s,b,.shiftBridge false) := by
  intro hk
  have hdirs : ym ≠ yp := by decide
  unfold shiftedStoreTile at hk
  simp only [hdirs,and_false,if_false,and_true] at hk
  split_ifs at hk
  · simp [storeKey] at hk
  · obtain ⟨a,ha⟩ := rawStore_source_role s' b' q t hr
    have hn := raw_no_bridge s s' b b' false a
    rw [ha] at hn
    exact hn hk

theorem store_bridge_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t ym=some (bridgePort s b false)) : t=(bridgeCell s b).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,bridgePort_key] at hk
  have hk1 := native_input_key s' b' q1 t1 ym _ hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      simp [storeBridge,tile2,storeKey,transition,ym,yp] at hk1
      obtain ⟨hs,hb⟩ := hk1
      subst s'; subst b'
      rfl
    · cases hmap
      exact False.elim (normal_no_bridgeInput s s' b b' q0 t0 hraw hk1)
  · cases hmap
    exact False.elim (normal_no_bridgeInput s s' b b' q0 t0 hraw hk1)

/-- The false crossing port has exactly the source's inserted bridge receiver
in the complete original odd station stock. -/
theorem station_bridge_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t ym=some (bridgePort s b false)) : t=(bridgeCell s b).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hr | hs | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
    simp only [Option.bind_some,bridgePort_key] at hk
    cases r <;> cases b' <;> by_cases htail : hasTail s'=true <;>
      simp [readerTile,rawTile,storeKey,htail,xm,xp,ym,yp,zm,zp] at hk
  · exact store_bridge_unique s s' b b' q t hs hf
  · have h := hn ym
    rw [hf] at h
    simp [bridgePort_key] at h

/-- The bridge lies in the west store column, away from the native terminal
patch; its two crossing ports retain the native wrapper. -/
theorem bridgeCell_faces (s : State) (b : Bool) :
    (bridgeCell s b).2=tile2 ym (bridgePort s b false) yp (bridgePort s b true) := by
  have hn : (storeBridge true s b).1 ≠ storeSite s b := by
    intro he
    have hx := congrArg (fun p : Position 3 => p 0) he
    simp [storeBridge,storeSite,storeX,pos] at hx
  change pos (storeX true) (sourceStoreY (step s b).1) 2 ≠ storeSite s b at hn
  have hdirs : ym ≠ yp := by decide
  funext e
  change nativeStoreTile true s b (storeBridge true s b).1 (storeBridge true s b).2 e=_
  by_cases hs : hasTail s=true <;> by_cases hy : e=ym <;> by_cases hp : e=yp <;>
    simp [nativeStoreTile,hn,wrapNative,bridgePort,storeBridge,tile2,hs,hy,hp,hdirs,Ne.symm hdirs]

theorem bridgeCell_mem (s : State) (b : Bool) :
    (bridgeCell s b).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  let role : StoreBridgeRole := ⟨⟨(s,b),Sum.inr (Sum.inr .topDrop)⟩,by
    simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,oddTerminal,storeX]⟩
  have hrole := shiftedStoreRole_mem (Sum.inr role)
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(bridgeCell s b).1,?_⟩
  have hmap : ((bridgeCell s b).1,(bridgeCell s b).2) ∈
      (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) := by
    refine List.mem_map.mpr ⟨_,hrole,?_⟩
    rfl
  simp only [stationPiece,nativePiece,List.mem_append]
  tauto

/-- The bridge receiver exists because topDrop is an actual source crossing
role, and is unique over the original odd station family. -/
theorem station_bridge_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre ym (some (bridgePort s b false)) =
      {(bridgeCell s b).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_bridge_receiver_unique s b t ht hf
  · rintro rfl
    refine ⟨bridgeCell_mem s b,?_⟩
    rw [bridgeCell_faces]
    simp [tile2]

theorem raw_crossing_role (s : State) (b : Bool) (a : StoreAtom (s,b))
    (h : (rawStoreRoleCell ⟨(s,b),a⟩).1=
      pos (storeX true) (sourceStoreY (step s b).1) 2) :
    rawStoreRoleCell ⟨(s,b),a⟩=storeTerminalCell (s,b) .topDrop := by
  cases a with
  | inl a =>
    have hy := congrArg (fun p : Position 3 => p 1) h
    have hqy : (rawStoreRoleCell ⟨(s,b),Sum.inl a⟩).1 1=sourceStartY b := by
      cases a <;> rfl
    change (rawStoreRoleCell ⟨(s,b),Sum.inl a⟩).1 1=sourceStoreY (step s b).1 at hy
    rw [hqy] at hy
    have hlt := sourceStartY_lt b (step s b).1
    omega
  | inr a =>
    cases a with
    | inl i =>
      have hy := congrArg (fun p : Position 3 => p 1) h
      change sourceStartY b+1+(i.val : Int)=sourceStoreY (step s b).1 at hy
      have hlt := north_raw_below s b i
      omega
    | inr a =>
      have hz := congrArg (fun p : Position 3 => p 2) h
      cases a <;> first
        | rfl
        | simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,oddTerminal,pos] at hz

theorem normal_top_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b')
    (hk : (shiftedStoreTile true s' b' q t ym).bind storeKey=
      some (true,s,b,.shiftBridge true)) :
    nativeStoreTile true s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile true s' b' q t) = (terminalCell s b .topDrop).2 := by
  have hdirs : ym ≠ yp := by decide
  unfold shiftedStoreTile at hk
  simp only [hdirs,and_false,if_false,and_true] at hk
  split_ifs at hk with hcross
  · simp [storeKey,transition] at hk
    obtain ⟨hs,hb⟩ := hk
    subst s'; subst b'
    obtain ⟨a,ha⟩ := rawStore_source_role s b q t hr
    have hh : (rawStoreRoleCell ⟨(s,b),a⟩).1=
        pos (storeX true) (sourceStoreY (step s b).1) 2 := by rw [ha]; exact hcross
    have he := raw_crossing_role s b a hh
    rw [ha] at he
    cases he
    rfl
  · obtain ⟨a,ha⟩ := rawStore_source_role s' b' q t hr
    have hn := raw_no_bridge s s' b b' true a
    rw [ha] at hn
    exact False.elim (hn hk)

theorem store_top_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t ym=some (bridgePort s b true)) : t=(terminalCell s b .topDrop).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,bridgePort_key] at hk
  have hk1 := native_input_key s' b' q1 t1 ym _ hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      simp [storeBridge,tile2,storeKey,ym,yp] at hk1
    · cases hmap
      exact normal_top_unique s s' b b' q0 t0 hraw hk1
  · cases hmap
    exact normal_top_unique s s' b b' q0 t0 hraw hk1

/-- The true crossing port receives the translated source topDrop, while
the inserted bridge receives the false crossing port. -/
theorem station_top_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t ym=some (bridgePort s b true)) : t=(terminalCell s b .topDrop).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hr | hs | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
    simp only [Option.bind_some,bridgePort_key] at hk
    cases r <;> cases b' <;> by_cases htail : hasTail s'=true <;>
      simp [readerTile,rawTile,storeKey,htail,xm,xp,ym,yp,zm,zp] at hk
  · exact store_top_unique s s' b b' q t hs hf
  · have h := hn ym
    rw [hf] at h
    simp [bridgePort_key] at h

theorem terminalBodyPort_key (s : State) (b : Bool) (k : TerminalBodyRole) :
    storeKey (terminalBodyPort s b k)=some (true,s,b,.repair (terminalBodyIndex k)) := by
  by_cases hs : hasTail s=true <;> simp [terminalBodyPort,hs,storeKey,transition]

theorem shifted_terminal_key (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (k : TerminalBodyRole)
    (h : (shiftedStoreTile true s' b' q t (terminalBodyFace k)).bind storeKey =
      some (true,s,b,.repair (terminalBodyIndex k))) :
    (t (terminalBodyFace k)).bind storeKey=some (true,s,b,.repair (terminalBodyIndex k)) := by
  unfold shiftedStoreTile at h
  split_ifs at h
  · simp [storeKey] at h
  · simp [storeKey] at h
  · exact h

theorem raw_terminal_role (s s' : State) (b b' : Bool) (k : TerminalBodyRole)
    (a : StoreAtom (s',b'))
    (h : ((rawStoreRoleCell ⟨(s',b'),a⟩).2 (terminalBodyFace k)).bind storeKey =
      some (true,s,b,.repair (terminalBodyIndex k))) :
    s'=s ∧ b'=b ∧ a=Sum.inr (Sum.inr (terminalBodyRole k)) := by
  cases a with
  | inl a =>
    cases k <;> cases a <;>
      simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,bridgeStartTile,
        northCornerTile,tile2,storeKey,terminalBodyFace,terminalBodyIndex,xp,xm,ym,yp,zm,zp] at h
  | inr a =>
    cases a with
    | inl i =>
      cases k <;> simp [rawStoreRoleCell,northRunTile,tile2,storeKey,terminalBodyFace,
        terminalBodyIndex,xp,xm,ym,yp,zm,zp] at h
    | inr a =>
      cases k <;> cases a <;>
        simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,oddTerminal,
          tile2,storeKey,transition,terminalBodyFace,terminalBodyIndex,xp,xm,ym,yp,zm,zp] at h
      all_goals exact ⟨h.1,h.2,rfl⟩

theorem normal_terminal_unique (s s' : State) (b b' : Bool) (k : TerminalBodyRole)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b')
    (hk : (t (terminalBodyFace k)).bind storeKey=some (true,s,b,.repair (terminalBodyIndex k))) :
    nativeStoreTile true s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile true s' b' q t) = (terminalCell s b (terminalBodyRole k)).2 := by
  obtain ⟨a,ha⟩ := rawStore_source_role s' b' q t hr
  have hh : ((rawStoreRoleCell ⟨(s',b'),a⟩).2 (terminalBodyFace k)).bind storeKey =
      some (true,s,b,.repair (terminalBodyIndex k)) := by rw [ha]; exact hk
  obtain ⟨hs,hb,hrole⟩ := raw_terminal_role s s' b b' k a hh
  subst s'; subst b'; subst a
  have hq := congrArg Prod.fst ha
  have ht := congrArg Prod.snd ha
  change (storeTerminalCell (s,b) (terminalBodyRole k)).1=q at hq
  change (storeTerminalCell (s,b) (terminalBodyRole k)).2=t at ht
  subst q; subst t
  rfl

theorem store_terminal_unique (s s' : State) (b b' : Bool) (k : TerminalBodyRole)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t (terminalBodyFace k)=some (terminalBodyPort s b k)) :
    t=(terminalCell s b (terminalBodyRole k)).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,terminalBodyPort_key] at hk
  have hk1 := native_input_key s' b' q1 t1 (terminalBodyFace k) _ hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      cases k <;> simp [storeBridge,tile2,storeKey,terminalBodyFace,xm,ym,yp,zp] at hk1
    · cases hmap
      exact normal_terminal_unique s s' b b' k q0 t0 hraw
        (shifted_terminal_key s s' b b' q0 t0 k hk1)
  · cases hmap
    exact normal_terminal_unique s s' b b' k q0 t0 hraw
      (shifted_terminal_key s s' b b' q0 t0 k hk1)

/-- Each odd repair input has its matching native source terminal receiver
throughout the original odd station inventory. -/
theorem station_terminal_receiver_unique (s : State) (b : Bool) (k : TerminalBodyRole)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t (terminalBodyFace k)=some (terminalBodyPort s b k)) :
    t=(terminalCell s b (terminalBodyRole k)).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hr | hs | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
    simp only [Option.bind_some,terminalBodyPort_key] at hk
    cases k <;> cases r <;> cases b' <;> by_cases htail : hasTail s'=true <;>
      simp [readerTile,rawTile,storeKey,terminalBodyFace,terminalBodyIndex,htail,xm,xp,ym,yp,zm,zp]
          at hk
  · exact store_terminal_unique s s' b b' k q t hs hf
  · have h := hn (terminalBodyFace k)
    rw [hf] at h
    simp [terminalBodyPort_key] at h

theorem terminalCell_mem (s : State) (b : Bool) (k : StoreTerminalRole) :
    (terminalCell s b k).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(terminalCell s b k).1,?_⟩
  have hrole := shiftedStoreRole_mem
    (Sum.inl (⟨(s,b),Sum.inr (Sum.inr k)⟩ : StorePathRole))
  have hmap : ((terminalCell s b k).1,(terminalCell s b k).2) ∈
      (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) := by
    refine List.mem_map.mpr ⟨_,hrole,?_⟩
    rfl
  simp only [stationPiece,nativePiece,List.mem_append]
  tauto

theorem topCell_input (s : State) (b : Bool) :
    (terminalCell s b .topDrop).2 ym=some (bridgePort s b true) := by
  by_cases hs : hasTail s=true <;>
    simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,northShift,
      nativeStoreTile,wrapNative,shiftedStoreTile,bridgePort,storeX,hs,ym,yp,xp,zm,pos]

theorem terminalCell_input (s : State) (b : Bool) (k : TerminalBodyRole) :
    (terminalCell s b (terminalBodyRole k)).2 (terminalBodyFace k)=
      some (terminalBodyPort s b k) := by
  cases k <;> by_cases hs : hasTail s=true <;>
    simp [terminalCell,terminalBodyRole,terminalBodyFace,terminalBodyIndex,
      storeTerminalCell,storeTerminalIndex,oddTerminal,northShift,nativeStoreTile,
      wrapNative,shiftedStoreTile,terminalBodyPort,storeX,tile2,hs,xp,xm,ym,yp,zm,zp,pos]

/-- The bridge's true output has the actual shifted topDrop singleton fibre. -/
theorem station_top_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre ym (some (bridgePort s b true)) =
      {(terminalCell s b .topDrop).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_top_receiver_unique s b t ht hf
  · rintro rfl
    exact ⟨terminalCell_mem s b .topDrop,topCell_input s b⟩

/-- All five odd terminal body fibres retain the source native patches. -/
theorem station_terminal_fibre (s : State) (b : Bool) (k : TerminalBodyRole) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (terminalBodyFace k)
      (some (terminalBodyPort s b k)) = {(terminalCell s b (terminalBodyRole k)).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_terminal_receiver_unique s b k t ht hf
  · rintro rfl
    exact ⟨terminalCell_mem s b (terminalBodyRole k),terminalCell_input s b k⟩

end Tile.Construction.Prefix.StoreRoute



end

-- source: Tile.Construction.Prefix.StoreSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.ResetReceivers

theorem initial_position (s : State) (b : Bool) (r : StoreInitialRole) :
    (initialCell s b r).1=initialPos b r := by
  rw [initialCell_eq]
  cases r <;> rfl

theorem initial_output (s : State) (b : Bool) (k : InitialEdge) :
    (initialCell s b (initialSource k)).2 (initialOut k) =
      some (initialPort s b (initialTarget k)) := by
  rw [initialCell_eq]
  cases k <;> by_cases hs : hasTail s=true <;>
    simp [initialSource,initialOut,initialTarget,storeInitialCell,startTile,
      startSecondTile,bridgeStartTile,tile2,wrapNative,initialPort,initialRawPort,
      hs,xp,xm,zp,zm]

theorem initial_receiving_fibre (s : State) (b : Bool) (k : InitialEdge) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (initialOut k).opposite
      (some (initialPort s b (initialTarget k))) = {(initialCell s b (initialTarget k)).2} := by
  have hx : xm.opposite=xp := by decide
  have hz : zp.opposite=zm := by decide
  cases k with
  | start => simpa [initialOut,initialTarget,initialFace,hx] using station_initial_fibre s b .second
  | second => simpa [initialOut,initialTarget,initialFace,hz] using station_initial_fibre s
                  b .bridgeStart
  | bridge => simpa [initialOut,initialTarget,initialFace,hz] using station_initial_fibre s
                  b .northCorner

theorem initial_other_faces (s : State) (b final : Bool) (k : InitialEdge)
    (e : Direction 3) (hne : e ≠ initialOut k) :
    nbr (initialCell s b (initialSource k)).1 e ∈ initialOccupied b final k ∨
      (initialCell s b (initialSource k)).2 e=none := by
  rw [initial_position]
  rcases e with ⟨axis,sign⟩
  by_cases hs : hasTail s = true
  all_goals cases k <;> cases b <;> cases final <;> fin_cases axis <;> cases sign
  all_goals first
    | exact False.elim (hne rfl)
    | exact Or.inl (by decide)
    | (right; rw [initialCell_eq]
       simp [initialSource,storeInitialCell,startTile,startSecondTile,bridgeStartTile,
         tile2,wrapNative,hs,xp,xm,yp,ym,zp,zm])

/-- The first three internal store edges, with the complete original station
receiver fibres and all preceding reader/source cells occupied. -/
theorem store_initial_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (k : InitialEdge)
    (hstrength : 0<S.glue.strength (initialPort s b (initialTarget k))) :
    LocalStepOK S (canonicalIndex S.tileSet) (initialOccupied b final k)
      ⟨initialCell s b (initialSource k),initialOut k,initialCell s b (initialTarget k)⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (initialCell s b (initialSource k)).1 (initialOut k) =
      (initialCell s b (initialTarget k)).1
    rw [initial_position,initial_position]
    cases k <;> cases b <;> decide
  · change (initialCell s b (initialTarget k)).1 ∉ initialOccupied b final k
    rw [initial_position]
    cases k <;> cases b <;> cases final <;> decide
  · change indexedIncoming S _ (initialCell s b (initialSource k)).2 (initialOut k) = _
    simp only [indexedIncoming,initial_output,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup
        ((initialOut k).opposite,some (initialPort s b (initialTarget k))) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre (initialOut k).opposite
          (some (initialPort s b (initialTarget k))) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hi,initial_receiving_fibre]
  · intro e he
    rcases initial_other_faces s b final k e he with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (initialCell s b (initialSource k)).2 e=∅
      rw [indexedIncoming,hn]

theorem north_position (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    (northCell s b i).1=northPos b i.val := northCell_position s b i

theorem north_output (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1))
    (hi : i.val+1<northRunCount b (step s b).1) :
    (northCell s b i).2 yp=some (northPort s b (i.val+1)) := by
  rw [northCell_faces]
  have hn : i.val+1 ≠ northRunCount b (step s b).1 := Nat.ne_of_lt hi
  by_cases hs : hasTail s=true <;>
    simp [wrapNative,northPort,hs,hn,yp,ym]

theorem north_fresh (b final : Bool) (j : Nat) :
    northPos b (j+1) ∉ northOccupied b final j := by
  simp only [northOccupied,Finset.mem_union,not_or]
  constructor
  · cases b <;> cases final <;>
      simp [northBaseOccupied,initialRoles,initialPos,entryOccupied,
        Tile.Construction.Prefix.ReaderSchedule.occupied,
            Tile.Construction.Prefix.ReaderSchedule.initialOccupied,
        Tile.Construction.Prefix.ReaderSchedule.ordinal,
            Tile.Construction.Prefix.ReaderSchedule.roles,
        readerPos,northPos,sourceStartY,storeX,pos] <;> omega
  · intro he
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp he
    have hy := congrArg (fun p : Position 3 => p 1) he
    change sourceStartY b+1+(k : Int)=sourceStartY b+1+((j+1 : Nat) : Int) at hy
    have hk' := Finset.mem_range.mp hk
    omega

theorem north_previous (b final : Bool) (j : Nat) :
    nbr (northPos b j) ym ∈ northOccupied b final j := by
  cases j with
  | zero =>
    apply Finset.mem_union_left
    cases b <;> cases final <;> decide
  | succ j =>
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨j,Finset.mem_range.mpr (Nat.lt_succ_self j),?_⟩
    ext a
    fin_cases a <;> simp [northPos,nbr,ym,pos,Direction.step,AxisSign.coefficient] <;> omega

theorem north_other_faces (s : State) (b final : Bool)
    (i : Fin (northRunCount b (step s b).1)) (e : Direction 3) (he : e ≠ yp) :
    nbr (northCell s b i).1 e ∈ northOccupied b final i.val ∨
      (northCell s b i).2 e=none := by
  by_cases hi : e=ym
  · subst e
    left
    rw [north_position]
    exact north_previous b final i.val
  · right
    rw [northCell_faces]
    by_cases hs : hasTail s=true <;> simp [wrapNative,hi,he,hs]

/-- Each nonfinal north-run edge uses the source-dependent successor and
canonical receivers from the full original odd station stock. -/
theorem store_north_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (i : Fin (northRunCount b (step s b).1))
    (hi : i.val+1<northRunCount b (step s b).1)
    (hstrength : 0<S.glue.strength (northPort s b (i.val+1))) :
    LocalStepOK S (canonicalIndex S.tileSet) (northOccupied b final i.val)
      ⟨northCell s b i,yp,northCell s b ⟨i.val+1,hi⟩⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (northCell s b i).1 yp=(northCell s b ⟨i.val+1,hi⟩).1
    rw [north_position,north_position]
    ext a
    fin_cases a <;> simp [northPos,nbr,yp,pos,Direction.step,AxisSign.coefficient] <;> omega
  · change (northCell s b ⟨i.val+1,hi⟩).1 ∉ northOccupied b final i.val
    rw [north_position]
    exact north_fresh b final i.val
  · change indexedIncoming S _ (northCell s b i).2 yp = _
    simp only [indexedIncoming,north_output s b i hi,hstrength,↓reduceIte]
    have hop : yp.opposite=ym := by decide
    rw [hop]
    have hindex : (canonicalIndex S.tileSet).lookup (ym,some (northPort s b (i.val+1))) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre ym
            (some (northPort s b (i.val+1))) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hindex,station_north_fibre s b ⟨i.val+1,hi⟩]
  · intro e he
    rcases north_other_faces s b final i e he with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (northCell s b i).2 e=∅
      rw [indexedIncoming,hn]

/-- Every source bit choice has a nonempty north run. -/
theorem northRun_pos (b w : Bool) : 0<northRunCount b w := by
  cases b <;> cases w <;> decide

/-- The north corner feeds the first dependent run role; its south face is
blocked by bridgeStart, which is already present in the source prefix. -/
theorem store_corner_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : 0<S.glue.strength (northPort s b 0)) :
    LocalStepOK S (canonicalIndex S.tileSet) (cornerOccupied b final)
      ⟨initialCell s b .northCorner,yp,northCell s b ⟨0,northRun_pos b (step s b).1⟩⟩ := by
  have hout : (initialCell s b .northCorner).2 yp=some (northPort s b 0) := by
    rw [initialCell_eq]
    by_cases hs : hasTail s=true <;>
      simp [storeInitialCell,northCornerTile,tile2,wrapNative,northPort,hs,ym,yp,zm]
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (initialCell s b .northCorner).1 yp=
      (northCell s b ⟨0,northRun_pos b (step s b).1⟩).1
    rw [initial_position,north_position]
    change nbr (initialPos b .northCorner) yp=northPos b 0
    cases b <;> decide
  · change (northCell s b ⟨0,northRun_pos b (step s b).1⟩).1 ∉ cornerOccupied b final
    rw [north_position]
    change northPos b 0 ∉ cornerOccupied b final
    cases b <;> cases final <;> decide
  · change indexedIncoming S _ (initialCell s b .northCorner).2 yp = _
    simp only [indexedIncoming,hout,hstrength,↓reduceIte]
    have hop : yp.opposite=ym := by decide
    rw [hop]
    have hindex : (canonicalIndex S.tileSet).lookup (ym,some (northPort s b 0)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre ym (some (northPort s b 0)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hindex,station_north_fibre s b ⟨0,northRun_pos b (step s b).1⟩]
  · intro e he
    by_cases hz : e=zm
    · subst e
      left
      change nbr (initialCell s b .northCorner).1 zm ∈ cornerOccupied b final
      rw [initial_position]
      cases b <;> cases final <;> decide
    · right
      have hnone : (initialCell s b .northCorner).2 e=none := by
        rw [initialCell_eq]
        by_cases hs : hasTail s=true <;>
          simp [storeInitialCell,northCornerTile,tile2,wrapNative,hs,hz,he]
      change indexedIncoming S _ (initialCell s b .northCorner).2 e=∅
      rw [indexedIncoming,hnone]

/-- Compose a source-indexed finite schedule from its adjacent steps and
exact occupied-prefix recurrence. This lemma makes no inventory assumptions. -/
theorem route_ofFn (S : System 3 Label) (index : PortIndex 3 Label)
    (n : Nat) (move : Fin n → Position 3 × PhysicalTile 3 Label)
    (occupied : Nat → Finset (Position 3))
    (hstep : ∀ j (hj : j+1<n), ∃ out,
      LocalStepOK S index (occupied j)
        ⟨move ⟨j,by omega⟩,out,move ⟨j+1,hj⟩⟩)
    (hoccupied : ∀ j (hj : j<n), occupied (j+1)=insert (move ⟨j,hj⟩).1 (occupied j)) :
    RouteOK S index (occupied 0) (List.ofFn move) := by
  induction n generalizing occupied with
  | zero => simp [List.ofFn_zero,RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.ofFn_succ,List.ofFn_zero,RouteOK]
    | succ n =>
      have ht := ih (fun i => move i.succ) (fun j => occupied (j+1))
        (by
          intro j hj
          simpa [Nat.add_assoc] using hstep (j+1) (by omega))
        (by
          intro j hj
          simpa [Nat.add_assoc] using hoccupied (j+1) (by omega))
      have hh := hstep 0 (by omega)
      have ho := hoccupied 0 (by omega)
      have hz (h : 0<n+2) : (⟨0,h⟩ : Fin (n+2))=0 := by
        apply Fin.ext
        simp
      have h1 (h : 0+1<n+2) : (⟨0+1,h⟩ : Fin (n+2))=(0 : Fin (n+1)).succ := by
        apply Fin.ext
        simp
      simpa only [List.ofFn_succ,RouteOK,ho,hz,h1] using And.intro hh ht

/-- The occupied source prefix grows by exactly the current run position. -/
theorem northOccupied_succ (b final : Bool) (j : Nat) :
    northOccupied b final (j+1)=insert (northPos b j) (northOccupied b final j) := by
  simp [northOccupied,Finset.range_add_one,Finset.image_insert,Finset.union_insert]

/-- The complete dependent north-run subroute, stopping before its inserted
bridge. The list is the source run's own Fin index order. -/
theorem store_north_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ j,0<S.glue.strength (northPort s b j)) :
    RouteOK S (canonicalIndex S.tileSet) (northOccupied b final 0)
      (List.ofFn (northCell s b)) := by
  apply route_ofFn S (canonicalIndex S.tileSet) _ (northCell s b) (northOccupied b final)
  · intro j hj
    exact ⟨yp,store_north_localStep S hstock s b final ⟨j,by omega⟩ hj (hstrength (j+1))⟩
  · intro j hj
    rw [north_position]
    exact northOccupied_succ b final j

/-- The final north-run output reaches the source-inserted crossing bridge,
not the translated top terminal. -/
theorem store_north_bridge_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (i : Fin (northRunCount b (step s b).1))
    (hi : i.val+1=northRunCount b (step s b).1)
    (hstrength : 0<S.glue.strength (bridgePort s b false)) :
    LocalStepOK S (canonicalIndex S.tileSet) (northOccupied b final i.val)
      ⟨northCell s b i,yp,bridgeCell s b⟩ := by
  have hpos : (bridgeCell s b).1=northPos b (i.val+1) := by
    have hh := northRun_height b (step s b).1
    have hy : sourceStoreY (step s b).1=sourceStartY b+1+((i.val+1 : Nat) : Int) := by
      rw [hi]
      omega
    simp [bridgeCell,storeBridge,northPos,hy]
  have hout : (northCell s b i).2 yp=some (bridgePort s b false) := by
    rw [northCell_faces]
    by_cases hs : hasTail s=true <;> simp [wrapNative,bridgePort,hs,hi,ym,yp]
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (northCell s b i).1 yp=(bridgeCell s b).1
    rw [north_position,hpos]
    ext a
    fin_cases a <;> simp [northPos,nbr,yp,pos,Direction.step,AxisSign.coefficient] <;> omega
  · change (bridgeCell s b).1 ∉ northOccupied b final i.val
    rw [hpos]
    exact north_fresh b final i.val
  · change indexedIncoming S _ (northCell s b i).2 yp = _
    simp only [indexedIncoming,hout,hstrength,↓reduceIte]
    have hop : yp.opposite=ym := by decide
    rw [hop]
    have hindex : (canonicalIndex S.tileSet).lookup (ym,some (bridgePort s b false)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre ym
            (some (bridgePort s b false)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hindex,station_bridge_fibre]
  · intro e he
    rcases north_other_faces s b final i e he with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (northCell s b i).2 e=∅
      rw [indexedIncoming,hn]

theorem terminal_position (s : State) (b : Bool) (k : StoreTerminalRole) :
    (terminalCell s b k).1=terminalPos (step s b).1 k := by
  cases k <;> simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,
    terminalPos,northShift,pos]

theorem terminal_output (s : State) (b : Bool) (k : TerminalBodyRole) :
    (terminalCell s b (terminalSource k)).2 (terminalOut k)=some (terminalBodyPort s b k) := by
  cases k <;> by_cases hs : hasTail s=true <;>
    simp [terminalCell,terminalSource,terminalOut,terminalBodyPort,terminalBodyIndex,
      storeTerminalCell,storeTerminalIndex,oddTerminal,northShift,nativeStoreTile,
      wrapNative,shiftedStoreTile,storeSite,storeX,tile2,hs,xp,xm,ym,yp,zm,zp,pos]

theorem terminal_other_faces (s : State) (b final : Bool) (k : TerminalBodyRole)
    (e : Direction 3) (he : e ≠ terminalOut k) :
    nbr (terminalCell s b (terminalSource k)).1 e ∈ terminalOccupied b final (step s b).1 k ∨
      (terminalCell s b (terminalSource k)).2 e=none := by
  rw [terminal_position]
  rcases e with ⟨axis,sign⟩
  cases k <;> fin_cases axis <;> cases sign
  all_goals first
    | exact False.elim (he rfl)
    | (left; generalize (step s b).1=w; cases b <;> cases final <;> cases w <;> decide)
    | (right; by_cases hs : hasTail s=true <;>
        simp [terminalCell,terminalSource,storeTerminalCell,storeTerminalIndex,
          oddTerminal,northShift,nativeStoreTile,wrapNative,shiftedStoreTile,
          storeSite,storeX,tile2,hs,xp,xm,ym,yp,zm,zp,pos] <;> omega)

/-- All five source terminal edges, including the final arrival at the
native-patched returnPort. No continuation from returnPort is asserted here. -/
theorem store_terminal_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (k : TerminalBodyRole)
    (hstrength : 0<S.glue.strength (terminalBodyPort s b k)) :
    LocalStepOK S (canonicalIndex S.tileSet) (terminalOccupied b final (step s b).1 k)
      ⟨terminalCell s b (terminalSource k),terminalOut k,
          terminalCell s b (terminalBodyRole k)⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (terminalCell s b (terminalSource k)).1 (terminalOut k)=
      (terminalCell s b (terminalBodyRole k)).1
    rw [terminal_position,terminal_position]
    generalize (step s b).1=w
    cases k <;> cases w <;> decide
  · change (terminalCell s b (terminalBodyRole k)).1 ∉ terminalOccupied b final (step s b).1 k
    rw [terminal_position]
    generalize (step s b).1=w
    cases k <;> cases b <;> cases final <;> cases w <;> decide
  · change indexedIncoming S _ (terminalCell s b (terminalSource k)).2 (terminalOut k)=_
    simp only [indexedIncoming,terminal_output,hstrength,↓reduceIte]
    have hop : (terminalOut k).opposite=terminalBodyFace k := by cases k <;> decide
    rw [hop]
    have hindex : (canonicalIndex S.tileSet).lookup
        (terminalBodyFace k,some (terminalBodyPort s b k)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre (terminalBodyFace k)
            (some (terminalBodyPort s b k)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hindex,station_terminal_fibre]
  · intro e he
    rcases terminal_other_faces s b final k e he with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (terminalCell s b (terminalSource k)).2 e=∅
      rw [indexedIncoming,hn]

/-- The complete six-role odd terminal subroute in its original source order. -/
theorem store_terminal_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ k,0<S.glue.strength (terminalBodyPort s b k)) :
    RouteOK S (canonicalIndex S.tileSet) (terminalBaseOccupied b final (step s b).1)
      (terminalRoles.map (terminalCell s b)) := by
  refine ⟨⟨_,store_terminal_localStep S hstock s b final .lowerTurn (hstrength .lowerTurn)⟩,?_⟩
  rw [terminal_position]
  refine ⟨⟨_,store_terminal_localStep S hstock s b final .eastZero (hstrength .eastZero)⟩,?_⟩
  rw [terminal_position]
  refine ⟨⟨_,store_terminal_localStep S hstock s b final .eastOne (hstrength .eastOne)⟩,?_⟩
  rw [terminal_position]
  refine ⟨⟨_,store_terminal_localStep S hstock s b final .eastDrop (hstrength .eastDrop)⟩,?_⟩
  rw [terminal_position]
  exact ⟨⟨_,store_terminal_localStep S hstock s b final .returnPort (hstrength .returnPort)⟩,
      True.intro⟩

/-- The inserted store bridge leads to the translated topDrop, preserving
the source insertion order [bridge, translated crossing]. -/
theorem store_bridge_top_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : 0<S.glue.strength (bridgePort s b true)) :
    LocalStepOK S (canonicalIndex S.tileSet) (northOccupied b final (northRunCount b (step s b).1))
      ⟨bridgeCell s b,yp,terminalCell s b .topDrop⟩ := by
  have hout : (bridgeCell s b).2 yp=some (bridgePort s b true) := by
    rw [bridgeCell_faces]
    simp [tile2,ym,yp]
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (bridgeCell s b).1 yp=(terminalCell s b .topDrop).1
    rw [terminal_position]
    change nbr (pos (storeX true) (sourceStoreY (step s b).1) 2) yp=
      terminalPos (step s b).1 .topDrop
    generalize (step s b).1=w
    cases w <;> decide
  · change (terminalCell s b .topDrop).1 ∉ northOccupied b final (northRunCount b (step s b).1)
    rw [terminal_position]
    generalize (step s b).1=w
    cases b <;> cases final <;> cases w <;> decide
  · change indexedIncoming S _ (bridgeCell s b).2 yp = _
    simp only [indexedIncoming,hout,hstrength,↓reduceIte]
    have hop : yp.opposite=ym := by decide
    rw [hop]
    have hindex : (canonicalIndex S.tileSet).lookup (ym,some (bridgePort s b true)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre ym (some (bridgePort s b true)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hindex,station_top_fibre]
  · intro e he
    by_cases hy : e=ym
    · subst e
      left
      change nbr (pos (storeX true) (sourceStoreY (step s b).1) 2) ym ∈
        northOccupied b final (northRunCount b (step s b).1)
      generalize (step s b).1=w
      cases b <;> cases final <;> cases w <;> decide
    · right
      have hn : (bridgeCell s b).2 e=none := by rw [bridgeCell_faces]; simp [tile2,hy,he]
      change indexedIncoming S _ (bridgeCell s b).2 e=∅
      rw [indexedIncoming,hn]

end Tile.Construction.Prefix.StoreSchedule



end

-- source: Tile.Construction.Prefix.StoreComposition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

/-- Join two checked routes at their common endpoint, inserting only the
strict prefix of the first route into the second route's occupied set. -/
theorem route_join (S : System 3 Label) (index : PortIndex 3 Label)
    (xs ys : List (Position 3 × PhysicalTile 3 Label))
    (middle : Position 3 × PhysicalTile 3 Label) (occupied : Finset (Position 3))
    (hfirst : RouteOK S index occupied (xs ++ [middle]))
    (hsecond : RouteOK S index
      (xs.foldl (fun o m => insert m.1 o) occupied) (middle :: ys)) :
    RouteOK S index occupied (xs ++ middle :: ys) := by
  induction xs generalizing occupied with
  | nil => exact hsecond
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨hfirst.1,hsecond⟩
    | cons b xs => exact ⟨hfirst.1,ih _ hfirst.2 hsecond⟩

/-- Bridge followed by all six source terminal cells; the bridge occupies
exactly the additional position required by the terminal segment certificate. -/
theorem bridge_terminal_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hb : 0<S.glue.strength (bridgePort s b true))
    (ht : ∀ k,0<S.glue.strength (terminalBodyPort s b k)) :
    RouteOK S (canonicalIndex S.tileSet)
      (northOccupied b final (northRunCount b (step s b).1))
      (bridgeCell s b :: terminalRoles.map (terminalCell s b)) := by
  exact ⟨⟨yp,store_bridge_top_localStep S hstock s b final hb⟩,
    store_terminal_routeOK S hstock s b final ht⟩

/-- The indexed occupancy recurrence is precisely the fold used by RouteOK. -/
theorem fold_ofFn (n : Nat)
    (move : Fin n → Position 3 × PhysicalTile 3 Label)
    (occupied : Nat → Finset (Position 3))
    (ho : ∀ j (hj : j<n), occupied (j+1)=insert (move ⟨j,hj⟩).1 (occupied j)) :
    (List.ofFn move).foldl (fun o m => insert m.1 o) (occupied 0)=occupied n := by
  induction n generalizing occupied with
  | zero => rfl
  | succ n ih =>
    have hz (h : 0<n+1) : (⟨0,h⟩ : Fin (n+1))=0 := by apply Fin.ext; simp
    have hzero := ho 0 (by omega)
    simp only [hz] at hzero
    rw [List.ofFn_succ,List.foldl_cons,←hzero]
    exact ih (fun i => move i.succ) (fun j => occupied (j+1)) (by
      intro j hj
      simpa [Nat.add_assoc] using ho (j+1) (by omega))

/-- Append a checked continuation after the last indexed source move. The
only new edge is the last move to the continuation's first move. -/
theorem route_extend_ofFn (S : System 3 Label) (index : PortIndex 3 Label)
    (n : Nat) (hn : 0<n) (move : Fin n → Position 3 × PhysicalTile 3 Label)
    (occupied : Nat → Finset (Position 3))
    (next : Position 3 × PhysicalTile 3 Label) (tail : List (Position 3 × PhysicalTile 3 Label))
    (ho : ∀ j (hj : j<n), occupied (j+1)=insert (move ⟨j,hj⟩).1 (occupied j))
    (hr : RouteOK S index (occupied 0) (List.ofFn move))
    (hl : ∀ i : Fin n, i.val+1=n → ∃ out,LocalStepOK S index (occupied i.val) ⟨move i,out,next⟩)
    (ht : RouteOK S index (occupied n) (next::tail)) :
    RouteOK S index (occupied 0) (List.ofFn move ++ next::tail) := by
  cases n with
  | zero => omega
  | succ n =>
    have hf := fold_ofFn n (fun i => move i.castSucc) occupied (by
      intro j hj
      exact ho j (by omega))
    have hlast := hl (Fin.last n) rfl
    have hnext := ho n (by omega)
    rw [List.ofFn_succ'] at hr ⊢
    simp only [List.concat_eq_append,List.append_assoc,List.singleton_append] at hr ⊢
    apply route_join S index (List.ofFn (fun i => move i.castSucc)) (next::tail)
      (move (Fin.last n)) (occupied 0) hr
    rw [hf]
    refine ⟨hlast,?_⟩
    have hlastEq (h : n<n+1) : (⟨n,h⟩ : Fin (n+1))=Fin.last n := by
      apply Fin.ext
      rfl
    simpa only [hnext,hlastEq] using ht

/-- The dependent north run now continues through the inserted bridge and
all six terminal source roles, using exactly its occupied-prefix recurrence. -/
theorem north_terminal_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hnorth : ∀ j,0<S.glue.strength (northPort s b j))
    (hbridge : ∀ out,0<S.glue.strength (bridgePort s b out))
    (hterminal : ∀ k,0<S.glue.strength (terminalBodyPort s b k)) :
    RouteOK S (canonicalIndex S.tileSet) (northOccupied b final 0)
      (List.ofFn (northCell s b) ++ bridgeCell s b :: terminalRoles.map (terminalCell s b)) := by
  apply route_extend_ofFn S (canonicalIndex S.tileSet) _ (northRun_pos b (step s b).1)
    (northCell s b) (northOccupied b final) (bridgeCell s b) (terminalRoles.map (terminalCell s b))
  · intro j hj
    rw [northCell_position]
    exact northOccupied_succ b final j
  · exact store_north_routeOK S hstock s b final hnorth
  · intro i hi
    exact ⟨yp,store_north_bridge_localStep S hstock s b final i hi (hbridge false)⟩
  · exact bridge_terminal_routeOK S hstock s b final (hbridge true) hterminal

theorem ofFn_nonempty (n : Nat) (hn : 0<n)
    (f : Fin n → Position 3 × PhysicalTile 3 Label) :
    ∃ rest,List.ofFn f=f ⟨0,hn⟩::rest := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨List.ofFn (fun i => f i.succ),?_⟩
    have hz : (0 : Fin (n+1))=⟨0,hn⟩ := by apply Fin.ext; simp
    simpa only [List.ofFn_succ] using
      congrArg (fun j => f j :: List.ofFn (fun i => f i.succ)) hz

/-- The complete store schedule has RouteOK. `store_source_schedule` identifies
this explicit list with the entire original shifted/native store list, without
any added premise. Exact occupied prefixes and the last native returnPort are
retained; no outgoing continuation from returnPort is asserted. -/
theorem store_routeOK_proof (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hinitial : ∀ k,0<S.glue.strength (initialPort s b (initialTarget k)))
    (hnorth : ∀ j,0<S.glue.strength (northPort s b j))
    (hbridge : ∀ out,0<S.glue.strength (bridgePort s b out))
    (hterminal : ∀ k,0<S.glue.strength (terminalBodyPort s b k)) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (initialRoles.map (initialCell s b) ++
        (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
        [bridgeCell s b] ++ terminalRoles.map (terminalCell s b)) := by
  have hpos (k : StoreInitialRole) : (initialCell s b k).1=initialPos b k := by
    rw [initialCell_eq]
    cases k <;> rfl
  have hfin : (List.finRange (northRunCount b (step s b).1)).map (northCell s b) =
      List.ofFn (northCell s b) := by
    change (List.ofFn (fun i : Fin (northRunCount b (step s b).1) => i)).map (northCell s b)=_
    rw [List.map_ofFn]
    rfl
  obtain ⟨rest,hr⟩ := ofFn_nonempty _ (northRun_pos b (step s b).1) (northCell s b)
  have hnt := north_terminal_routeOK S hstock s b final hnorth hbridge hterminal
  rw [hfin,hr]
  simp only [initialRoles,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.append_assoc]
  refine ⟨⟨_,store_initial_localStep S hstock s b final .start (hinitial .start)⟩,?_⟩
  rw [hpos]
  refine ⟨⟨_,store_initial_localStep S hstock s b final .second (hinitial .second)⟩,?_⟩
  rw [hpos]
  refine ⟨⟨_,store_initial_localStep S hstock s b final .bridge (hinitial .bridge)⟩,?_⟩
  rw [hpos]
  refine ⟨⟨_,store_corner_localStep S hstock s b final (hnorth 0)⟩,?_⟩
  rw [hpos]
  have ho : insert (initialPos b .northCorner) (cornerOccupied b final)=northOccupied b final
      0 := by
    simp [cornerOccupied,initialOccupied,initialOrdinal,initialRoles,northOccupied,
        northBaseOccupied]
  change RouteOK S (canonicalIndex S.tileSet)
    (insert (initialPos b .northCorner) (cornerOccupied b final))
    (northCell s b ⟨0,northRun_pos b (step s b).1⟩ :: rest ++
      bridgeCell s b :: terminalRoles.map (terminalCell s b))
  rw [ho]
  simpa only [hr,List.cons_append] using hnt

end Tile.Construction.Prefix.StoreComposition



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.StoreComposition in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.ResetReceivers in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.StoreRoute in
open Tile.Construction.Prefix.StoreSchedule in
theorem solution :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hinitial : ∀ k,0<S.glue.strength (initialPort s b (initialTarget k)))
    (hnorth : ∀ j,0<S.glue.strength (northPort s b j))
    (hbridge : ∀ out,0<S.glue.strength (bridgePort s b out))
    (hterminal : ∀ k,0<S.glue.strength (terminalBodyPort s b k)),
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (initialRoles.map (initialCell s b) ++
        (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
        [bridgeCell s b] ++ terminalRoles.map (terminalCell s b)) :=
  @Tile.Construction.Prefix.StoreComposition.store_routeOK_proof
end
