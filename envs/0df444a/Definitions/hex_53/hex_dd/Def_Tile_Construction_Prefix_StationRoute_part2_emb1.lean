-- Prove2me | Definitions.hex_53.hex_dd.Def_Tile_Construction_Prefix_StationRoute_part2_emb1
-- name    : Tile_Construction_Prefix_StationRoute_part2_emb1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:57:05.41061+00:00
-- url     : https://prove2.me/theorems/53dd385c-9799-422a-b8ac-ff495b15847e
-- title:
--   Tile.Construction.Prefix.StationRoute (part 2, embedded part 1 of 5)
-- statement:
--   Embedded part 1 of 5 of the second definition part of module `Tile.Construction.Prefix.StationRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`. Together the five parts contain the proofs of the lemmas that the second definition part cites (copied verbatim from the Lean proofs, every declaration renamed with a `_defemb` suffix, simp attributes and instances made local), in dependency order; each part imports its predecessor.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StationRoute.lean

import Definitions.hex_70.hex_ae.Def_Tile_Construction_Prefix_ReturnOrder
import Definitions.hex_b8.hex_f2.Def_Tile_Construction_Prefix_StoreExit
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

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.Transition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.State

theorem trigger_iff_defemb0 (s : State) (b : Bool) :
    isTrigger s b = true ↔
      ∃ p : Prefix bodyWords, s = .body p ∧ p.1 = [false, false] ∧ b = false := by
  cases s <;> simp [isTrigger]

end Tile.Construction.Prefix.Transition



end

-- source: Tile.Construction.Prefix.ReturnLoTransition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnLoTransition

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

theorem symbolStep_normal_defemb0 (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    symbolStep words options p b output cont finish=
      match (options.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => (b,.bad)
      | some w => if h : p.1 ++ [b] ∈ prefixes words then
          ((output w).getD p.1.length b,cont ⟨p.1 ++ [b],h⟩)
        else ((output w).getD p.1.length b,finish w) := rfl

/-- A symbol step fails, extends exactly the observed prefix, or finishes. -/
theorem symbolStep_next_cases_defemb0 (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    (symbolStep words options p b output cont finish).2=.bad ∨
    (∃ h : p.1 ++ [b] ∈ prefixes words,
      (symbolStep words options p b output cont finish).2=cont ⟨p.1 ++ [b],h⟩) ∨
    (∃ w,(symbolStep words options p b output cont finish).2=finish w) := by
  rw [symbolStep_normal_defemb0]
  split
  · exact Or.inl rfl
  · rename_i w hw
    split_ifs with hp
    · exact Or.inr (Or.inl ⟨hp,rfl⟩)
    · exact Or.inr (Or.inr ⟨w,rfl⟩)

theorem emptyBody_ne_entryPrefix_defemb0 : emptyBody ≠ entryPrefix := by
  intro h
  have hv := congrArg Subtype.val h
  simp [emptyBody, entryPrefix] at hv

theorem append_entry_defemb0 (p : List Bool) (b : Bool)
    (h : p ++ [b]=[false,false,false]) : p=[false,false] ∧ b=false := by
  cases p with
  | nil => simp at h
  | cons a p =>
      cases p with
      | nil => simp at h
      | cons c p =>
          cases p with
          | nil =>
              simp only [List.cons_append,List.nil_append,List.cons.injEq,and_true] at h
              simpa [h.1,h.2.1,h.2.2]
          | cons d p =>
              have hl := congrArg List.length h
              simp at hl

theorem symbol_entry_cont_defemb0 {words : Finset Word} {options : List Word}
    {p : Prefix words} {b : Bool} {output : Word → Word}
    {cont : Prefix words → State} {finish : Word → State}
    (hn : (symbolStep words options p b output cont finish).2=.body entryPrefix)
    (hf : ∀ w,finish w≠.body entryPrefix) :
    ∃ h : p.1 ++ [b] ∈ prefixes words,cont ⟨p.1 ++ [b],h⟩=.body entryPrefix := by
  rcases symbolStep_next_cases_defemb0 words options p b output cont finish with he | ⟨hp,he⟩ | ⟨w,he⟩
  · rw [hn] at he; cases he
  · exact ⟨hp,he.symm.trans hn⟩
  · exact False.elim (hf w (he.symm.trans hn))

/-- Only the BODY-prefix continuation can enter the nonempty prefix 000.
The proof splits control constructors and inverts symbolStep; no state census. -/
theorem entry_predecessor_defemb0 (s : State) (b : Bool)
    (hnext : (step s b).2=.body entryPrefix) : isTrigger s b=true := by
  cases s <;> simp only [step] at hnext
  all_goals first
    | (solve | cases b <;> cases hnext)
    | (obtain ⟨hp,he⟩ := symbol_entry_cont_defemb0 hnext (by
         intro w
         first | (solve | simp [emptyBody_ne_entryPrefix_defemb0]) | (split_ifs <;> simp [emptyBody_ne_entryPrefix_defemb0]))
       first
       | (solve | simp [entryPrefix] at he)
       | (simp only [State.body.injEq] at he
          have hv := congrArg Subtype.val he
          obtain ⟨hprefix,hbit⟩ := append_entry_defemb0 _ _ hv
          simp [isTrigger,hprefix,hbit]))

/-- A trigger's actual source transition enters precisely BODY prefix 000. -/
theorem trigger_next_entry_defemb0 (s : State) (b : Bool) (ht : isTrigger s b=true) :
    (step s b).2=.body entryPrefix := by
  obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff_defemb0 s b).mp ht
  simp only [step]
  rw [symbolStep_normal_defemb0]
  have hh : (bodyOptions.filter fun w => p.1 ++ [false] <+: w).head?=
      some (separatorWord false) := by rw [hp]; rfl
  rw [hh]
  have hm : p.1 ++ [false] ∈ prefixes bodyWords := by
    rw [hp]
    exact separator_prefix_mem ⟨3,by decide⟩
  dsimp only
  rw [dif_pos hm]
  apply congrArg State.body
  apply Subtype.ext
  simpa [entryPrefix] using congrArg (fun xs => xs ++ [false]) hp

/-- LO successor equality preserves the trigger patch. No predecessor
injectivity is assumed; both transitions are inverted through the prefix grammar. -/
theorem isTrigger_eq_of_next_eq_defemb0 (s s' : State) (b b' : Bool)
    (hn : (step s b).2=(step s' b').2) : isTrigger s b=isTrigger s' b' := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro ht
    apply entry_predecessor_defemb0 s' b'
    rw [← hn]
    exact trigger_next_entry_defemb0 s b ht
  · intro ht
    apply entry_predecessor_defemb0 s b
    rw [hn]
    exact trigger_next_entry_defemb0 s' b' ht

end Tile.Construction.Prefix.ReturnLoTransition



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

@[local simp]
theorem mem_expectedPortEntries_iff_defemb0
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff_defemb0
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
      exact (mem_expectedPortEntries_iff_defemb0 tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff_defemb0 tileSet key.1 key.2 tile).mpr hphysical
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
theorem canonicalIndex_checkB_defemb0 (T : Finset (PhysicalTile d Label)) :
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

attribute [local instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre_defemb0 {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

end Family

attribute [local instance] Tile.Construction.Family.Inventory.fintype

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

/-- Every role is present in shiftedReturnPiece; bridge roles retain the
source predicate instead of installing an unconditional extra bridge. -/
theorem shiftedReturnRole_mem_defemb0 (r : ShiftedReturnRole) :
    shiftedReturnRoleCell r ∈ Tile.Construction.Prefix.StationShift.shiftedReturnPiece true
      (returnRoleInput r).1 (returnRoleInput r).2 := by
  cases r with
  | inl r =>
      apply List.mem_flatMap.mpr
      refine ⟨r.2, by exact List.mem_finRange r.2, ?_⟩
      change shiftedReturnRoleCell (.inl r) ∈ _
      split_ifs <;> simp [shiftedReturnRoleCell, returnRoleInput]
  | inr r =>
      apply List.mem_flatMap.mpr
      refine ⟨r.val.2, by exact List.mem_finRange r.val.2, ?_⟩
      simp only [returnRoleInput, r.property, if_true, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inr rfl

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
theorem rawStore_source_role_defemb0 (s : Tile.Construction.Prefix.State.State) (b : Bool)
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

-- source: Tile.Construction.Prefix.ReturnInternal
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreExit

theorem internalLabel_key_defemb0 (s : State) (b : Bool) (k : InternalPort) :
    internalKey (internalLabel s b k)=some (true,s,b,k) := by
  cases k <;> unfold internalLabel <;> split_ifs <;> rfl

theorem downDown_none_defemb0 (l : Label) (h : internalKey l=none) :
    internalKey (.downDown l)=none := by
  cases l <;> simp_all [internalKey]

theorem wrap_noInternal_defemb0 (s : State) (t : PhysicalTile 3 Label) (h : NoInternal t) :
    NoInternal (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d with
    | none => simp [ht]
    | some l =>
      have hl := h d
      simp only [ht,Option.bind_some] at hl
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none_defemb0 l hl
  · exact h d

theorem rawReader_noInternal_defemb0 (s : State) (b : Bool) (r : Role) :
    NoInternal (rawTile true s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

theorem reader_noInternal_defemb0 (s : State) (b : Bool) (r : Role) :
    NoInternal (readerTile true s b r) := by
  intro d
  have hr := rawReader_noInternal_defemb0 s b r d
  have hm : ((rawTile true s b r d).map Label.downDown).bind internalKey=none := by
    cases ht : rawTile true s b r d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at hr
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none_defemb0 l hr
  unfold readerTile
  split_ifs <;> first | exact hr | exact hm | rfl

theorem rawStore_noInternal_defemb0 (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoInternal (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,internalKey,
          northKey] <;> split_ifs <;> simp_all [internalKey,northKey]
  | inr a =>
    cases a with
    | inl i => simp [rawStoreRoleCell,northRunTile,tile2,internalKey,
                northKey]; split_ifs <;> simp_all [internalKey,northKey]
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,internalKey,northKey] <;> split_ifs <;> simp_all [internalKey,northKey]

theorem shiftedStore_noInternal_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoInternal t) : NoInternal (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

theorem nativeStore_noInternal_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoInternal t) : NoInternal (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noInternal_defemb0 s t h d

theorem store_source_noInternal_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoInternal (nativeStoreTile true s b q t) := by
  apply nativeStore_noInternal_defemb0
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role_defemb0 s b q0 t0 hr
  have ht : NoInternal t0 := by simpa only [ha] using rawStore_noInternal_defemb0 s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noInternal_defemb0 s b q0 t0 ht
  · cases hm
    exact shiftedStore_noInternal_defemb0 s b q0 t0 ht

theorem nativeLo_noInternal_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoInternal t) : NoInternal (nativeLoTile true s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noInternal_defemb0 s t h d

theorem lo_source_noInternal_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedLoTail true s b) :
    NoInternal (nativeLoTile true s b q t) := by
  apply nativeLo_noInternal_defemb0
  simp only [shiftedLoTail,↓reduceIte,oddLoTail,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro d
  simp only [tile2]
  split_ifs <;> rfl

theorem marker_noInternal_defemb0 (s : State) (i : Fin 90) : NoInternal (markerTile true s i) := by
  intro d
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noInternal_defemb0 (i : Fin 534) :
    NoInternal (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro d
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noInternal_defemb0 (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoInternal (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro d
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noInternal_defemb0 (s : State) (b : Bool) : NoInternal (forkTile true s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

theorem double_noInternal_defemb0 (s : State) (b : Bool) (i : Fin 30) :
    NoInternal (doubleTile true s b i) := by
  intro d
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem native_source_cases_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    ReturnOccurrence s b q t ∨ NoInternal t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noInternal_defemb0 s b r
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noInternal_defemb0 s b q0 t0 hm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noInternal_defemb0 s b i
    · simp at h
  · exact Or.inl (List.mem_map.mp h)
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact lo_source_noInternal_defemb0 s b q0 t0 hm

theorem station_source_cases_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    ReturnOccurrence s b q t ∨ NoInternal t := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases_defemb0 s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noInternal_defemb0 (step s b).2 i
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noInternal_defemb0 i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noInternal_defemb0 s b _ i
  · right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noInternal_defemb0 s b

/-- Any internal return receiver in the complete station stock belongs to
an actual shifted return source role after its final native patch. -/
theorem station_internal_source_defemb0 (s : State) (b : Bool) (k : InternalPort)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (hf : t d=some (internalLabel s b k)) :
    ∃ (s' : State) (b' : Bool) (q : Position 3),ReturnOccurrence s' b' q t := by
  obtain ⟨s',b',q,hq⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases_defemb0 s' b' q t hq with hr | hn
  · exact ⟨s',b',q,hr⟩
  · have h := hn d
    rw [hf] at h
    simp [internalLabel_key_defemb0] at h

theorem downDown_key_defemb0 (l : Label) :
    internalKey (.downDown l)=internalKey l ∨ internalKey (.downDown l)=none := by
  cases l <;> simp [internalKey]

theorem wrap_range_defemb0 (s : State) (b : Bool) (t : PhysicalTile 3 Label)
    (h : ∀ d,FromState s b ((t d).bind internalKey)) :
    ∀ d,FromState s b (((wrapNative s t) d).bind internalKey) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d with
    | none =>
      simp only [ht,Option.map_none,Option.bind_none]
      exact Or.inl rfl
    | some l =>
      simp only [ht,Option.map_some,Option.bind_some]
      have hr := h d
      simp only [ht,Option.bind_some] at hr
      rcases downDown_key_defemb0 l with he | he
      · simpa only [Option.map_some,Option.bind_some,he] using hr
      · exact Or.inl he
  · exact h d

theorem nativeReturn_range_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : ∀ d,FromState s b ((t d).bind internalKey)) :
    ∀ d,FromState s b (((nativeReturnTile true s b q t) d).bind internalKey) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | exact Or.inl rfl | exact wrap_range_defemb0 s b t h d

theorem northPath_range_defemb0 (s : State) (b : Bool) (n : Nat) :
    FromState s b (internalKey (.north (.returnPath (transition true s b) n))) := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ⟨.path n,rfl⟩

theorem shiftedReturn_range_defemb0 (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    ∀ d,FromState s b (((shiftedReturnTile true s b i) d).bind internalKey) := by
  intro d
  dsimp only [shiftedReturnTile,returnTile]
  split_ifs <;> first
    | exact northPath_range_defemb0 s b i.val
    | exact northPath_range_defemb0 s b (i.val+1)
    | exact Or.inl rfl
    | exact Or.inr ⟨.bridge false,rfl⟩
    | exact Or.inr ⟨.bridge true,rfl⟩

theorem returnBridge_range_defemb0 (s : State) (b : Bool) :
    ∀ d,FromState s b (((returnBridge true s b).2 d).bind internalKey) := by
  intro d
  dsimp only [returnBridge,tile2]
  split_ifs <;> first
    | exact Or.inl rfl
    | exact Or.inr ⟨.bridge false,rfl⟩
    | exact Or.inr ⟨.bridge true,rfl⟩

theorem returnSource_range_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s b) :
    ∀ d,FromState s b (((nativeReturnTile true s b q t) d).bind internalKey) := by
  apply nativeReturn_range_defemb0
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact shiftedReturn_range_defemb0 s b i
    · cases hm; exact returnBridge_range_defemb0 s b
  · cases hm; exact shiftedReturn_range_defemb0 s b i

/-- The internal label recovers the original source state and read bit. Thus
subsequent receiver proofs range only over this station's real return roles. -/
theorem station_internal_source_state_defemb0 (s : State) (b : Bool) (k : InternalPort)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (hf : t d=some (internalLabel s b k)) :
    ∃ q : Position 3,ReturnOccurrence s b q t := by
  obtain ⟨s',b',q,hr⟩ := station_internal_source_defemb0 s b k t ht d hf
  obtain ⟨⟨q0,t0⟩,hm,he⟩ := hr
  cases he
  have hk := returnSource_range_defemb0 s' b' q0 t0 hm d
  rw [hf] at hk
  change FromState s' b' (internalKey (internalLabel s b k)) at hk
  rw [internalLabel_key_defemb0] at hk
  rcases hk with hk | ⟨k',hk⟩
  · cases hk
  · simp only [Option.some.injEq,Prod.mk.injEq,true_and] at hk
    obtain ⟨hs,hb,hk⟩ := hk
    subst s'
    subst b'
    exact ⟨q0,⟨(q0,t0),hm,rfl⟩⟩

end Tile.Construction.Prefix.ReturnInternal



end

-- source: Tile.Construction.Prefix.ReturnPath
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnPath

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnInternal Tile.Construction.Prefix.ResetReceivers

theorem ordinary_geometry_defemb0 (w : Bool) :
    ∀ (i : Fin (returnPoints true w).length)
      (hn : i.val+1<(returnPoints true w).length),
      crossesDown true w i=false →
      nbr (pathPos w i) (toward (returnPoint true w i) (successor true w i))=
        pathPos w ⟨i.val+1,hn⟩ := by
  cases w <;> decide

theorem intoBridge_geometry_defemb0 (w : Bool) :
    ∀ (i : Fin (returnPoints true w).length), crossesDown true w i=true →
      nbr (pathPos w i) (toward (returnPoint true w i) (successor true w i))=
        pos 5 (sourceStoreY w) 3 := by
  cases w <;> decide

theorem outOfBridge_geometry_defemb0 (w : Bool) :
    ∀ (i : Fin (returnPoints true w).length)
      (hn : i.val+1<(returnPoints true w).length), crossesDown true w i=true →
      nbr (pos 5 (sourceStoreY w) 3) ym=pathPos w ⟨i.val+1,hn⟩ := by
  cases w <;> decide

theorem toLo_geometry_defemb0 (w : Bool) :
    ∀ (i : Fin (returnPoints true w).length),
      i.val+1=(returnPoints true w).length →
      nbr (pathPos w i) (toward (returnPoint true w i) (successor true w i))=
        northShift (sourceStoreY w) (pos 7 1 0) := by
  cases w <;> decide

/-- All four source edge forms have exact lattice adjacency, including both
sides of the inserted bridge and the final patched LO singleton. -/
theorem edge_geometry_defemb0 (s : State) (b : Bool) (e : Edge s b) :
    nbr (current s b e).1 (out s b e)=(next s b e).1 := by
  cases e with
  | ordinary i hn hc => exact ordinary_geometry_defemb0 (step s b).1 i hn hc
  | intoBridge i hc => exact intoBridge_geometry_defemb0 (step s b).1 i hc
  | outOfBridge i hc hn => exact outOfBridge_geometry_defemb0 (step s b).1 i hn hc
  | toLo i hl => exact toLo_geometry_defemb0 (step s b).1 i hl

end Tile.Construction.Prefix.ReturnPath



end

-- source: Tile.Construction.Prefix.ReturnFaces
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnFaces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnInternal Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.ReturnPath

theorem turns_defemb0 (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    toward (returnPoint true w i) (predecessor true w i) ≠
      toward (returnPoint true w i) (successor true w i) := by
  cases w <;> decide

/-- A source downward crossing emits south; consumed by the bridge receiver fibre. -/
theorem crossing_out_defemb0 (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    crossesDown true w i=true →
      toward (returnPoint true w i) (successor true w i)=ym := by
  cases w <;> decide

theorem crossing_in_defemb0 (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    crossesIn true w i=true →
      toward (returnPoint true w i) (predecessor true w i)=yp := by
  cases w <;> decide

theorem output_patch_free_defemb0 (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    pathPos w i=pos 3 (sourceStoreY w+1) 0 →
      toward (returnPoint true w i) (successor true w i)≠xm ∧
      toward (returnPoint true w i) (successor true w i)≠zm := by
  cases w <;> decide

theorem native_output_defemb0 (s : State) (b : Bool) (i : PathIndex s b)
    (t : PhysicalTile 3 Label) :
    nativeReturnTile true s b (pathPos (step s b).1 i) t
      (toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i))=
    wrapNative s t
      (toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)) := by
  by_cases hs : hasTail s=true
  · by_cases hq : pathPos (step s b).1 i=returnSite s b
    · have h := output_patch_free_defemb0 (step s b).1 i hq
      simp [nativeReturnTile,hs,hq,h.1,h.2]
    · simp [nativeReturnTile,hs,hq]
  · simp [nativeReturnTile,hs]

/-- The translated path role emits its original successor port, with the
crossing port changed to bridge-in and the native tail wrapper retained. -/
theorem path_output_defemb0 (s : State) (b : Bool) (i : PathIndex s b) :
    (roleCell (pathRole s b i)).2
      (toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i))=
    some (wrapped s (if crossesDown true (step s b).1 i then
      .north (.bridge (transition true s b) 1 false)
      else if i.val+1<(returnPoints true (step s b).1).length then
        .north (.returnPath (transition true s b) (i.val+1))
      else .north (.lo true (step s b).2 0))) := by
  change nativeReturnTile true s b (pathPos (step s b).1 i) (shiftedReturnTile true s b i) _=_
  rw [native_output_defemb0]
  have ht := turns_defemb0 (step s b).1 i
  have hi : ¬(crossesIn true (step s b).1 i=true ∧
      toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)=yp) := by
    rintro ⟨hc,he⟩
    exact ht ((crossing_in_defemb0 (step s b).1 i hc).trans he.symm)
  by_cases hc : crossesDown true (step s b).1 i=true
  · have ho := crossing_out_defemb0 (step s b).1 i hc
    by_cases hs : hasTail s=true <;>
      simp [wrapNative,shiftedReturnTile,hc,ho,wrapped,hs]
  · by_cases hs : hasTail s=true <;>
      simp [wrapNative,shiftedReturnTile,hc,hi,returnTile,Ne.symm ht,wrapped,hs]

theorem input_patch_free_defemb0 (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    0 < i.val → pathPos w i≠pos 3 (sourceStoreY w+1) 0 := by
  cases w <;> decide

/-- Every noninitial path role receives either the predecessor path port or
bridge-out; the first-cell double entrance patch cannot affect these roles. -/
theorem path_input_defemb0 (s : State) (b : Bool) (i : PathIndex s b) (hp : 0 < i.val) :
    (roleCell (pathRole s b i)).2
      (toward (returnPoint true (step s b).1 i) (predecessor true (step s b).1 i))=
    some (wrapped s (if crossesIn true (step s b).1 i then
      .north (.bridge (transition true s b) 1 true)
      else .north (.returnPath (transition true s b) i.val))) := by
  have hq := input_patch_free_defemb0 (step s b).1 i hp
  have ht := turns_defemb0 (step s b).1 i
  have hd : ¬(crossesDown true (step s b).1 i=true ∧
      toward (returnPoint true (step s b).1 i) (predecessor true (step s b).1 i)=ym) := by
    rintro ⟨hc,he⟩
    exact ht (he.trans (crossing_out_defemb0 (step s b).1 i hc).symm)
  change nativeReturnTile true s b (pathPos (step s b).1 i) (shiftedReturnTile true s b i) _=_
  by_cases hc : crossesIn true (step s b).1 i=true
  · have hi := crossing_in_defemb0 (step s b).1 i hc
    have hne : yp ≠ ym := by decide
    by_cases hs : hasTail s=true <;>
      simp [nativeReturnTile,returnSite,hq,wrapNative,shiftedReturnTile,hd,hc,hi,wrapped,hs,hne]
  · by_cases hs : hasTail s=true <;>
      simp [nativeReturnTile,returnSite,hq,wrapNative,shiftedReturnTile,hd,hc,returnTile,wrapped,hs]

/-- The inserted bridge retains its north input and south output after the
native patch, since its x-coordinate separates it from the return entrance. -/
theorem bridge_faces_defemb0 (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown true (step s b).1 i=true) :
    (roleCell (bridgeRole s b i hc)).2 yp=
      some (wrapped s (.north (.bridge (transition true s b) 1 false))) ∧
    (roleCell (bridgeRole s b i hc)).2 ym=
      some (wrapped s (.north (.bridge (transition true s b) 1 true))) := by
  have hq : pos 5 (sourceStoreY (step s b).1) 3≠returnSite s b := by
    intro h
    have := congrFun h 0
    simp [returnSite,pos] at this
  by_cases hs : hasTail s=true <;>
    simp [roleCell,bridgeRole,shiftedReturnRoleCell,shiftedReturnRoleTile,returnRoleInput,
      nativeReturnTile,returnBridge,hq,wrapNative,hs,tile2,wrapped,yp,ym]

theorem last_not_crossing_defemb0 (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    i.val+1=(returnPoints true w).length → crossesDown true w i=false := by
  cases w <;> decide

/-- Every semantic source edge exposes its canonical continuation port. -/
theorem edge_output_defemb0 (s : State) (b : Bool) (e : Edge s b) :
    (current s b e).2 (out s b e)=some (port s b e) := by
  cases e with
  | ordinary i hn hc =>
      simpa [current,out,port,hc,hn,internalLabel,wrapped] using path_output_defemb0 s b i
  | intoBridge i hc =>
      simpa [current,out,port,hc,internalLabel,wrapped] using path_output_defemb0 s b i
  | outOfBridge i hc hn =>
      simpa [current,out,port,internalLabel,wrapped] using (bridge_faces_defemb0 s b i hc).2
  | toLo i hl =>
      have hc := last_not_crossing_defemb0 (step s b).1 i hl
      have hn : ¬i.val+1<(returnPoints true (step s b).1).length := by omega
      simpa [current,out,port,hc,hn] using path_output_defemb0 s b i

theorem reverse_direction_defemb0 (w : Bool) :
    ∀ (i : Fin (returnPoints true w).length)
      (hn : i.val+1<(returnPoints true w).length),
      (toward (returnPoint true w i) (successor true w i)).opposite=
        toward (returnPoint true w ⟨i.val+1,hn⟩) (predecessor true w ⟨i.val+1,hn⟩) := by
  cases w <;> decide

theorem next_crossing_defemb0 (w : Bool) :
    ∀ (i : Fin (returnPoints true w).length)
      (hn : i.val+1<(returnPoints true w).length),
      crossesIn true w ⟨i.val+1,hn⟩=crossesDown true w i := by
  cases w <;> decide

/-- The final source role emits east toward the patched LO singleton. -/
theorem last_direction_defemb0 (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    i.val+1=(returnPoints true w).length →
      toward (returnPoint true w i) (successor true w i)=xp := by
  cases w <;> decide

/-- The final native LO patch preserves its westward successor-state input. -/
theorem lo_input_defemb0 (s : State) (b : Bool) :
    (loCell s b).2 xm=some (wrapped s (.north (.lo true (step s b).2 0))) := by
  by_cases hs : hasTail s=true <;>
    simp [loCell,oddLoRoleTile,nativeLoTile,wrapNative,wrapped,hs,tile2,xm,xp,zp,zm]

/-- The next original source role receives precisely the emitting port on the
opposite face. This asserts the intended bond, separately from uniqueness. -/
theorem edge_input_defemb0 (s : State) (b : Bool) (e : Edge s b) :
    (next s b e).2 (out s b e).opposite=some (port s b e) := by
  cases e with
  | ordinary i hn hc =>
      have hr := reverse_direction_defemb0 (step s b).1 i hn
      have hi := (next_crossing_defemb0 (step s b).1 i hn).trans hc
      change (roleCell (pathRole s b ⟨i.val+1,hn⟩)).2 _=_
      simp only [out]
      rw [hr]
      simpa [port,internalLabel,wrapped,hi] using
        path_input_defemb0 s b ⟨i.val+1,hn⟩ (by change 0 < i.val+1; omega)
  | intoBridge i hc =>
      have ho := crossing_out_defemb0 (step s b).1 i hc
      have hop : ym.opposite=yp := by decide
      simpa [next,out,port,ho,hop,internalLabel,wrapped] using (bridge_faces_defemb0 s b i hc).1
  | outOfBridge i hc hn =>
      have hi := (next_crossing_defemb0 (step s b).1 i hn).trans hc
      have hd := crossing_in_defemb0 (step s b).1 ⟨i.val+1,hn⟩ hi
      have hop : ym.opposite=yp := by decide
      simpa [next,out,port,internalLabel,wrapped,hi,hd,hop] using
        path_input_defemb0 s b ⟨i.val+1,hn⟩ (by change 0 < i.val+1; omega)
  | toLo i hl =>
      have ho := last_direction_defemb0 (step s b).1 i hl
      have hop : xp.opposite=xm := by decide
      simpa [next,out,port,ho,hop] using lo_input_defemb0 s b

theorem first_position_defemb0 (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    pathPos w i=pos 3 (sourceStoreY w+1) 0 ↔ i.val=0 := by
  cases w <;> decide

theorem first_input_defemb0 (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    i.val=0 → toward (returnPoint true w i) (predecessor true w i)=xm := by
  cases w <;> decide

theorem shifted_other_defemb0 (s : State) (b : Bool) (i : PathIndex s b) (d : Direction 3)
    (hin : d≠toward (returnPoint true (step s b).1 i) (predecessor true (step s b).1 i))
    (hout : d≠toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)) :
    shiftedReturnTile true s b i d=none := by
  have hd : ¬(crossesDown true (step s b).1 i=true ∧ d=ym) := by
    rintro ⟨hc,he⟩
    exact hout (he.trans (crossing_out_defemb0 (step s b).1 i hc).symm)
  have hi : ¬(crossesIn true (step s b).1 i=true ∧ d=yp) := by
    rintro ⟨hc,he⟩
    exact hin (he.trans (crossing_in_defemb0 (step s b).1 i hc).symm)
  simp [shiftedReturnTile,hd,hi,returnTile,hin,hout]

/-- Apart from its actual input and output, a native path role is blank.
The proof explicitly keeps the changed first-cell tail entrance. -/
theorem path_other_defemb0 (s : State) (b : Bool) (i : PathIndex s b) (d : Direction 3)
    (hin : d≠pathIn s b i)
    (hout : d≠toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)) :
    (roleCell (pathRole s b i)).2 d=none := by
  change nativeReturnTile true s b (pathPos (step s b).1 i) (shiftedReturnTile true s b i) d=none
  by_cases hs : hasTail s=true
  · by_cases hz : i.val=0
    · have hq := (first_position_defemb0 (step s b).1 i).mpr hz
      have hi := first_input_defemb0 (step s b).1 i hz
      have hn : d≠zm := by simpa [pathIn,hs,hz] using hin
      by_cases hx : d=xm
      · simp [nativeReturnTile,returnSite,hs,hq,hx]
      · have hr := shifted_other_defemb0 s b i d (by simpa [hi] using hx) hout
        simp [nativeReturnTile,returnSite,hs,hq,hx,hn,wrapNative,hr]
    · have hq : pathPos (step s b).1 i≠returnSite s b := by
        intro h
        exact hz ((first_position_defemb0 (step s b).1 i).mp h)
      have hr := shifted_other_defemb0 s b i d (by simpa [pathIn,hs,hz] using hin) hout
      simp [nativeReturnTile,hs,hq,wrapNative,hr]
  · have hr := shifted_other_defemb0 s b i d (by simpa [pathIn,hs] using hin) hout
    simp [nativeReturnTile,hs,wrapNative,hr]

/-- The bridge has only its north input and south output. -/
theorem bridge_other_defemb0 (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown true (step s b).1 i=true) (d : Direction 3)
    (hn : d≠yp) (hs : d≠ym) : (roleCell (bridgeRole s b i hc)).2 d=none := by
  have hq : pos 5 (sourceStoreY (step s b).1) 3≠returnSite s b := by
    intro h
    have := congrFun h 0
    simp [returnSite,pos] at this
  by_cases ht : hasTail s=true <;>
    simp [roleCell,bridgeRole,shiftedReturnRoleCell,shiftedReturnRoleTile,returnRoleInput,
      nativeReturnTile,returnBridge,hq,wrapNative,ht,tile2,hn,hs]

end Tile.Construction.Prefix.ReturnFaces



end

-- source: Tile.Construction.Prefix.ReturnOrder
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnOrder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ReturnFaces

open Tile.Construction.Prefix.ResetReceivers

/-- Current cells agree with the exact source order. -/
theorem edgeAt_current_defemb0 (s : State) (b : Bool) (k : Fin (Count (step s b).1-1)) :
    current s b (edgeAt s b k)=move s b ⟨k.val,by have := k.isLt; omega⟩ := by
  have hc := crossing_room (step s b).1
  have hk := k.isLt
  simp only [Count] at hk
  dsimp only [edgeAt]
  split_ifs <;> simp only [current,move,ordered,pathCell]
  all_goals split_ifs <;> try omega
  all_goals first
    | rfl
    | (apply congrArg (fun i => roleCell (pathRole s b i)); apply Fin.ext; dsimp only; omega)

/-- Successor cells agree with the next index of the exact source order. -/
theorem edgeAt_next_defemb0 (s : State) (b : Bool) (k : Fin (Count (step s b).1-1)) :
    next s b (edgeAt s b k)=move s b ⟨k.val+1,by have := k.isLt; omega⟩ := by
  have hc := crossing_room (step s b).1
  have hk := k.isLt
  simp only [Count] at hk
  dsimp only [edgeAt]
  split_ifs <;> simp only [next,move,ordered,pathCell]
  all_goals split_ifs <;> try omega
  all_goals first
    | rfl
    | (apply congrArg (fun i => roleCell (pathRole s b i)); apply Fin.ext; dsimp only; omega)

theorem map_ordered_defemb0 {α β : Type} (f : α → β) (w : Bool)
    (path : Fin (returnPoints true w).length → α) (bridge lo : α) (j : Fin (Count w)) :
    f (ordered w path bridge lo j)=ordered w (fun i => f (path i)) (f bridge) (f lo) j := by
  unfold ordered
  split_ifs <;> rfl

/-- Source face patches do not change this geometry projection. -/
theorem move_position_defemb0 (s : State) (b : Bool) (j : Fin (Count (step s b).1)) :
    (move s b j).1=point (step s b).1 j :=
  map_ordered_defemb0 Prod.fst (step s b).1 (pathCell s b) (bridgeCell s b) (loCell s b) j

theorem point_injective_defemb0 (w : Bool) : Function.Injective (point w) := by
  cases w <;> decide

theorem point_bounds_defemb0 (w : Bool) : ∀ j : Fin (Count w),
    3≤point w j 0 ∧ point w j 0≤7 ∧ 0≤point w j 2 := by
  cases w <;> decide

/-- Injectivity and the separation of the incoming prefix supply freshness
for every successive source cell, without checking generated coordinates. -/
theorem next_fresh_defemb0 (base : Finset (Position 3)) (w : Bool)
    (hb : ∀ q ∈ base,Before q) (j : Fin (Count w)) (n : Nat) (hn : n≤j.val) :
    point w j ∉ occupied base w n := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · have h := hb _ hm
    have hg := point_bounds_defemb0 w j
    rcases h with h | h | h <;> omega
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm
    have hij := point_injective_defemb0 w he
    have hi := (Finset.mem_filter.mp hi).2
    subst i
    omega

theorem incoming_parent_defemb0 (w tail : Bool) : ∀ j : Fin (Count w),
    nbr (point w j) (incoming w tail j)=
      if j.val=0 then parent w tail
      else point w ⟨j.val-1,by have := j.isLt; omega⟩ := by
  cases w <;> cases tail <;> decide

/-- Every active source cell's other faces are blank except its input. -/
theorem move_other_defemb0 (s : State) (b : Bool) (j : Fin (Count (step s b).1))
    (hj : j.val<Count (step s b).1-1) (d : Direction 3)
    (hin : d≠incoming (step s b).1 (hasTail s) j)
    (hout : d≠outgoing (step s b).1 j) : (move s b j).2 d=none := by
  have hc := crossing_room (step s b).1
  have hb : crossesDown true (step s b).1 ⟨crossing (step s b).1,by omega⟩=true :=
    (crossing_iff (step s b).1 _).mpr rfl
  simp only [move,incoming,outgoing,ordered] at hin hout ⊢
  split_ifs at hin hout ⊢ <;> first
    | exact path_other_defemb0 s b _ d hin hout
    | exact bridge_other_defemb0 s b _ hb d hin hout
    | (simp only [Count] at hj; omega)

/-- Semantic edge output agrees with the original list's output direction. -/
theorem edgeAt_out_defemb0 (s : State) (b : Bool) (k : Fin (Count (step s b).1-1)) :
    out s b (edgeAt s b k)=outgoing (step s b).1 ⟨k.val,by have := k.isLt; omega⟩ := by
  have hc := crossing_room (step s b).1
  have hk := k.isLt
  simp only [Count] at hk
  dsimp only [edgeAt]
  split_ifs <;> simp only [out,outgoing,ordered,rawOut]
  all_goals split_ifs <;> try omega
  all_goals first
    | rfl
    | (apply congrArg (fun i => toward (returnPoint true (step s b).1 i)
          (successor true (step s b).1 i)); apply Fin.ext; dsimp only; omega)

/-- The input neighbor is either the actual entrance parent or an earlier
source cell, hence occupied in the exact recurrence. -/
theorem input_occupied_defemb0 (base : Finset (Position 3)) (w tail : Bool)
    (hb : parent w tail ∈ base) (j : Fin (Count w)) :
    nbr (point w j) (incoming w tail j) ∈ occupied base w j.val := by
  rw [incoming_parent_defemb0]
  by_cases hz : j.val=0
  · simp only [hz,if_true]
    exact Finset.mem_union_left _ hb
  · simp only [hz,if_false]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨⟨j.val-1,by have := j.isLt; omega⟩,?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change j.val-1<j.val
    omega

end Tile.Construction.Prefix.ReturnOrder



end

-- source: Tile.Construction.Prefix.ReturnReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnInternal Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.ReturnPath

open Tile.Construction.Prefix.ReturnFaces Tile.Construction.Prefix.StoreExit

theorem raw_of_native_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (d : Direction 3) (n : NorthPort)
    (hf : nativeReturnTile true s b q t d=some (wrapped s (.north n))) :
    t d=some (.north n) := by
  by_cases hs : hasTail s=true
  · unfold nativeReturnTile at hf
    split_ifs at hf <;>
      cases ht : t d <;> simp_all [wrapNative,wrapped]
  · simpa [nativeReturnTile,wrapNative,wrapped,hs] using hf

/-- A path label occurs only on its indexed receiver or its predecessor's
emitting face. Bridge replacements cannot create another occurrence. -/
theorem path_occurrence_defemb0 (s : State) (b : Bool) (k : Nat) (i : PathIndex s b)
    (d : Direction 3)
    (hf : (roleCell (pathRole s b i)).2 d=some (internalLabel s b (.path k))) :
    (i.val=k+1 ∧ d=toward (returnPoint true (step s b).1 i) (predecessor true (step s b).1 i)) ∨
    (i.val=k ∧ d=toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)) := by
  change nativeReturnTile true s b (pathPos (step s b).1 i) (shiftedReturnTile true s b i) d=_ at hf
  have hr := raw_of_native_defemb0 s b _ _ d (.returnPath (transition true s b) (k+1)) hf
  dsimp only [shiftedReturnTile,returnTile] at hr
  split_ifs at hr <;> simp_all

theorem bridge_no_path_defemb0 (s : State) (b : Bool) (k : Nat) (d : Direction 3) :
    nativeReturnTile true s b (returnBridge true s b).1 (returnBridge true s b).2 d ≠
      some (internalLabel s b (.path k)) := by
  intro hf
  have hr := raw_of_native_defemb0 s b _ _ d (.returnPath (transition true s b) (k+1)) hf
  dsimp only [returnBridge,tile2] at hr
  split_ifs at hr <;> simp_all

/-- A canonical internal path receiver is an actual translated path role of
this station; the conditional bridge cannot receive a returnPath label. -/
theorem station_path_source_defemb0 (s : State) (b : Bool) (k : Nat)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (hf : t d=some (internalLabel s b (.path k))) :
    ∃ i : PathIndex s b,t=(roleCell (pathRole s b i)).2 := by
  obtain ⟨q,⟨⟨q0,t0⟩,hm,he⟩⟩ := station_internal_source_state_defemb0 s b (.path k) t ht d hf
  cases he
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact ⟨i,rfl⟩
    · cases hm; exact False.elim (bridge_no_path_defemb0 s b k d hf)
  · cases hm; exact ⟨i,rfl⟩

/-- Full odd station-stock uniqueness at an ordinary return edge. Source
indices identify the receiver; the emitting occurrence lies on the opposite face. -/
theorem station_path_unique_defemb0 (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints true (step s b).1).length)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t (toward (returnPoint true (step s b).1 i)
        (successor true (step s b).1 i)).opposite=
      some (internalLabel s b (.path i.val))) :
    t=(roleCell (pathRole s b ⟨i.val+1,hn⟩)).2 := by
  obtain ⟨j,rfl⟩ := station_path_source_defemb0 s b i.val t ht _ hf
  rcases path_occurrence_defemb0 s b i.val j _ hf with ⟨hj,hd⟩ | ⟨hj,hd⟩
  · have he : j=⟨i.val+1,hn⟩ := Fin.ext hj
    cases he
    rfl
  · have he : j=i := Fin.ext hj
    subst j
    exact False.elim (Direction.opposite_ne_self _ hd)

theorem native_return_mem_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ shiftedReturnPiece true s b) :
    nativeReturnTile true s b q t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,q,?_⟩
  have hmap : (q,nativeReturnTile true s b q t) ∈
      (shiftedReturnPiece true s b).map (fun (q,t) => (q,nativeReturnTile true s b q t)) :=
    List.mem_map.mpr ⟨(q,t),hm,rfl⟩
  simp only [stationPiece,nativePiece,List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmap)))))

/-- Existing source-role membership specializes generic native-return inclusion. -/
theorem role_mem_defemb0 (r : ShiftedReturnRole) :
    (roleCell r).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  exact native_return_mem_defemb0 (returnRoleInput r).1 (returnRoleInput r).2
    (shiftedReturnRoleCell r).1 (shiftedReturnRoleCell r).2 (shiftedReturnRole_mem_defemb0 r)

/-- The ordinary source edge has exactly its actual successor as receiver in
the entire typed odd station stock, without generated row assumptions. -/
theorem station_path_fibre_defemb0 (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints true (step s b).1).length)
    (hc : crossesDown true (step s b).1 i=false) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out s b (.ordinary i hn hc)).opposite
      (some (port s b (.ordinary i hn hc)))=
      {(next s b (.ordinary i hn hc)).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre_defemb0,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_path_unique_defemb0 s b i hn t ht hf
  · rintro rfl
    exact ⟨role_mem_defemb0 (pathRole s b ⟨i.val+1,hn⟩),edge_input_defemb0 s b (.ordinary i hn hc)⟩

theorem station_internal_cells_defemb0 (s : State) (b : Bool) (k : InternalPort)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (hf : t d=some (internalLabel s b k)) :
    (∃ i : PathIndex s b,t=(roleCell (pathRole s b i)).2) ∨ t=(bridgeCell s b).2 := by
  obtain ⟨q,⟨⟨q0,t0⟩,hm,he⟩⟩ := station_internal_source_state_defemb0 s b k t ht d hf
  cases he
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact Or.inl ⟨i,rfl⟩
    · cases hm; exact Or.inr rfl
  · cases hm; exact Or.inl ⟨i,rfl⟩

theorem path_bridge_occurrence_defemb0 (s : State) (b : Bool) (v : Bool)
    (i : PathIndex s b) (d : Direction 3)
    (hf : (roleCell (pathRole s b i)).2 d=some (internalLabel s b (.bridge v))) :
    if v then crossesIn true (step s b).1 i=true ∧ d=yp
    else crossesDown true (step s b).1 i=true ∧ d=ym := by
  change nativeReturnTile true s b (pathPos (step s b).1 i) (shiftedReturnTile true s b i) d=_ at hf
  have hr := raw_of_native_defemb0 s b _ _ d (.bridge (transition true s b) 1 v) hf
  cases v <;> dsimp only [shiftedReturnTile,returnTile] at hr <;>
    split_ifs at hr <;> simp_all

theorem bridge_occurrence_defemb0 (s : State) (b : Bool) (v : Bool) (d : Direction 3)
    (hf : (bridgeCell s b).2 d=some (internalLabel s b (.bridge v))) :
    d=if v then ym else yp := by
  have hr := raw_of_native_defemb0 s b _ _ d (.bridge (transition true s b) 1 v) hf
  cases v <;> dsimp only [returnBridge,tile2] at hr <;>
    split_ifs at hr <;> simp_all

theorem crossing_index_defemb0 (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    crossesDown true w i=true → i.val=if w then 11 else 7 := by
  cases w <;> decide

theorem crossed_index_defemb0 (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    crossesIn true w i=true → i.val=if w then 12 else 8 := by
  cases w <;> decide

/-- Bridge-in is received only by the inserted bridge in the actual stock. -/
theorem station_bridge_in_unique_defemb0 (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown true (step s b).1 i=true)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t yp=some (internalLabel s b (.bridge false))) :
    t=(roleCell (bridgeRole s b i hc)).2 := by
  rcases station_internal_cells_defemb0 s b (.bridge false) t ht yp hf with ⟨j,rfl⟩ | he
  · have h := path_bridge_occurrence_defemb0 s b false j yp hf
    have hne : yp ≠ ym := by decide
    exact False.elim (hne h.2)
  · exact he

/-- Bridge-out is received only by the next translated source role; the
bridge's own output is on the other face. -/
theorem station_bridge_out_unique_defemb0 (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown true (step s b).1 i=true)
    (hn : i.val+1<(returnPoints true (step s b).1).length)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t yp=some (internalLabel s b (.bridge true))) :
    t=(roleCell (pathRole s b ⟨i.val+1,hn⟩)).2 := by
  rcases station_internal_cells_defemb0 s b (.bridge true) t ht yp hf with ⟨j,rfl⟩ | he
  · have hj := (path_bridge_occurrence_defemb0 s b true j yp hf).1
    have hi := crossing_index_defemb0 (step s b).1 i hc
    have hj := crossed_index_defemb0 (step s b).1 j hj
    have he : j=⟨i.val+1,hn⟩ := by
      apply Fin.ext
      change j.val=i.val+1
      split_ifs at hi hj <;> omega
    cases he
    rfl
  · rw [he] at hf
    have hd := bridge_occurrence_defemb0 s b true yp hf
    have hne : yp ≠ ym := by decide
    exact False.elim (hne hd)

/-- Actual bridge-in receiver fibre in the entire typed odd station stock. -/
theorem station_bridge_in_fibre_defemb0 (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown true (step s b).1 i=true) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out s b (.intoBridge i hc)).opposite
      (some (port s b (.intoBridge i hc)))={(next s b (.intoBridge i hc)).2} := by
  have ho := crossing_out_defemb0 (step s b).1 i hc
  have hop : ym.opposite=yp := by decide
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre_defemb0,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    apply station_bridge_in_unique_defemb0 s b i hc t ht
    simpa [out,ho,hop,port] using hf
  · rintro rfl
    exact ⟨role_mem_defemb0 (bridgeRole s b i hc),edge_input_defemb0 s b (.intoBridge i hc)⟩

/-- Actual bridge-out receiver fibre in the entire typed odd station stock. -/
theorem station_bridge_out_fibre_defemb0 (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown true (step s b).1 i=true)
    (hn : i.val+1<(returnPoints true (step s b).1).length) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out s b (.outOfBridge i hc hn)).opposite
      (some (port s b (.outOfBridge i hc hn)))={(next s b (.outOfBridge i hc hn)).2} := by
  have hop : ym.opposite=yp := by decide
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre_defemb0,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    apply station_bridge_out_unique_defemb0 s b i hc hn t ht
    simpa [out,hop,port] using hf
  · rintro rfl
    exact ⟨role_mem_defemb0 (pathRole s b ⟨i.val+1,hn⟩),edge_input_defemb0 s b (.outOfBridge i hc hn)⟩

end Tile.Construction.Prefix.ReturnReceiver



end

-- source: Tile.Construction.Prefix.ReturnLoReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnLoReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ReturnFaces

open Tile.Construction.Prefix.ReturnLoTransition

theorem downDown_none_defemb0 (l : Label) (h : loKey l=none) :
    loKey (.downDown l)=none := by
  cases l <;> simp_all [loKey]

theorem wrap_noLo_defemb0 (s : State) (t : PhysicalTile 3 Label) (h : NoLo t) :
    NoLo (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d with
    | none => simp [ht]
    | some l =>
      have hl := h d
      simp only [ht,Option.bind_some] at hl
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none_defemb0 l hl
  · exact h d

theorem rawReader_noLo_defemb0 (s : State) (b : Bool) (r : Role) :
    NoLo (rawTile true s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

theorem reader_noLo_defemb0 (s : State) (b : Bool) (r : Role) :
    NoLo (readerTile true s b r) := by
  intro d
  have hr := rawReader_noLo_defemb0 s b r d
  have hm : ((rawTile true s b r d).map Label.downDown).bind loKey=none := by
    cases ht : rawTile true s b r d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at hr
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none_defemb0 l hr
  unfold readerTile
  split_ifs <;> first | exact hr | exact hm | rfl

theorem rawStore_noLo_defemb0 (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoLo (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,loKey,northLoKey] <;> split_ifs <;> simp_all [loKey,
          northLoKey]
  | inr a =>
    cases a with
    | inl i => simp [rawStoreRoleCell,northRunTile,tile2,loKey,
                northLoKey]; split_ifs <;> simp_all [loKey,northLoKey]
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,loKey,northLoKey] <;> split_ifs <;> simp_all [loKey,northLoKey]

theorem shiftedStore_noLo_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoLo t) : NoLo (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

theorem nativeStore_noLo_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoLo t) : NoLo (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noLo_defemb0 s t h d

theorem store_source_noLo_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoLo (nativeStoreTile true s b q t) := by
  apply nativeStore_noLo_defemb0
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role_defemb0 s b q0 t0 hr
  have ht : NoLo t0 := by simpa only [ha] using rawStore_noLo_defemb0 s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noLo_defemb0 s b q0 t0 ht
  · cases hm
    exact shiftedStore_noLo_defemb0 s b q0 t0 ht

theorem marker_noLo_defemb0 (s : State) (i : Fin 90) : NoLo (markerTile true s i) := by
  intro d
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noLo_defemb0 (i : Fin 534) :
    NoLo (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro d
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noLo_defemb0 (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoLo (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro d
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noLo_defemb0 (s : State) (b : Bool) : NoLo (forkTile true s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

theorem double_noLo_defemb0 (s : State) (b : Bool) (i : Fin 30) :
    NoLo (doubleTile true s b i) := by
  intro d
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem wrap_noLo_face_defemb0 (s : State) (t : PhysicalTile 3 Label) (d : Direction 3)
    (h : (t d).bind loKey=none) : ((wrapNative s t) d).bind loKey=none := by
  unfold wrapNative
  split_ifs
  · cases ht : t d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at h
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none_defemb0 l h
  · exact h

theorem return_last_direction_defemb0 (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    i.val+1=(returnPoints true w).length →
    toward (returnPoint true w i) (successor true w i)=xp := by
  cases w <;> decide

theorem return_path_noLo_xm_defemb0 (s : State) (b : Bool) (i : PathIndex s b) :
    (shiftedReturnTile true s b i xm).bind loKey=none := by
  dsimp only [shiftedReturnTile,returnTile]
  split_ifs with h0 h1 h2 h3 h4 <;> first
    | rfl
    | (have hi : i.val+1=(returnPoints true (step s b).1).length := by omega
       have ho := return_last_direction_defemb0 (step s b).1 i hi
       have hne : xm ≠ xp := by decide
       exact False.elim (hne (h3.trans ho)))

theorem nativeReturn_noLo_xm_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (t xm).bind loKey=none) :
    (nativeReturnTile true s b q t xm).bind loKey=none := by
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noLo_face_defemb0 s t xm h

theorem return_source_noLo_xm_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s b) :
    (nativeReturnTile true s b q t xm).bind loKey=none := by
  apply nativeReturn_noLo_xm_defemb0
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact return_path_noLo_xm_defemb0 s b i
    · cases hm
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact return_path_noLo_xm_defemb0 s b i

theorem native_source_cases_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    t=(loCell s b).2 ∨ (t xm).bind loKey=none := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noLo_defemb0 s b r xm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noLo_defemb0 s b q0 t0 hm xm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noLo_defemb0 s b i xm
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact return_source_noLo_xm_defemb0 s b q0 t0 hm
  · left
    simpa [shiftedLoTail,oddLoTail,loCell,oddLoRoleTile] using congrArg Prod.snd
      (List.mem_singleton.mp (show (q,t) ∈ [loCell s b] from h))

theorem station_source_cases_defemb0 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    t=(loCell s b).2 ∨ (t xm).bind loKey=none := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases_defemb0 s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noLo_defemb0 (step s b).2 i xm
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noLo_defemb0 i xm
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noLo_defemb0 s b _ i xm
  · right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noLo_defemb0 s b xm

/-- Every LO0 receiver on xm in the actual odd station stock is a final
native LO source role. No claim of predecessor-state injectivity is made. -/
theorem station_lo_source_defemb0 (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xm=some (wrapped s (.north (.lo true (step s b).2 0)))) :
    ∃ s' b',t=(loCell s' b').2 := by
  obtain ⟨s',b',q,hq⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases_defemb0 s' b' q t hq with he | hn
  · exact ⟨s',b',he⟩
  · rw [hf] at hn
    by_cases hs : hasTail s=true <;> simp [wrapped,hs,loKey,northLoKey] at hn

theorem lo_position_defemb0 (w : Bool) :
    northShift (sourceStoreY w) (pos 7 1 0)=pos 7 1 0 := by
  cases w <;> rfl

theorem lo_eq_of_shape_defemb0 (s s' : State) (b b' : Bool)
    (ht : hasTail s=hasTail s') (hn : (step s b).2=(step s' b').2) :
    (loCell s b).2=(loCell s' b').2 := by
  have htrigger := isTrigger_eq_of_next_eq_defemb0 s s' b b' hn
  simp only [loCell,oddLoRoleTile,lo_position_defemb0,nativeLoTile,wrapNative,ht,hn,htrigger]

/-- LO input equality recovers wrapper parity and successor, exactly the
information needed by the patched tile. It does not recover the predecessor. -/
theorem lo_tile_unique_defemb0 (s s' : State) (b b' : Bool)
    (hf : (loCell s' b').2 xm=some (wrapped s (.north (.lo true (step s b).2 0)))) :
    (loCell s' b').2=(loCell s b).2 := by
  rw [lo_input_defemb0] at hf
  by_cases hs : hasTail s=true <;> by_cases hs' : hasTail s'=true
  · have hn : (step s' b').2=(step s b).2 := by simpa [wrapped,hs,hs'] using hf
    exact lo_eq_of_shape_defemb0 s' s b' b (hs'.trans hs.symm) hn
  · simp [wrapped,hs,hs'] at hf
  · simp [wrapped,hs,hs'] at hf
  · have hn : (step s' b').2=(step s b).2 := by simpa [wrapped,hs,hs'] using hf
    have ht : hasTail s'=hasTail s := by simp [Bool.eq_false_iff.mpr hs',Bool.eq_false_iff.mpr hs]
    exact lo_eq_of_shape_defemb0 s' s b' b ht hn

/-- The final LO receiver is unique in the full typed odd station inventory. -/
theorem station_lo_unique_defemb0 (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xm=some (wrapped s (.north (.lo true (step s b).2 0)))) :
    t=(loCell s b).2 := by
  obtain ⟨s',b',rfl⟩ := station_lo_source_defemb0 s b t ht hf
  exact lo_tile_unique_defemb0 s s' b b' hf

theorem lo_mem_defemb0 (s : State) (b : Bool) :
    (loCell s b).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(loCell s b).1,?_⟩
  have hm : loCell s b ∈ (shiftedLoTail true s b).map
      (fun (q,t) => (q,nativeLoTile true s b q t)) := by
    change loCell s b ∈ [loCell s b]
    simp
  simp only [stationPiece,nativePiece,List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))

/-- The actual return-to-LO source port has its one canonical receiver. -/
theorem station_lo_fibre_defemb0 (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm
      (some (wrapped s (.north (.lo true (step s b).2 0))))={(loCell s b).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre_defemb0,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_lo_unique_defemb0 s b t ht hf
  · rintro rfl
    exact ⟨lo_mem_defemb0 s b,lo_input_defemb0 s b⟩

end Tile.Construction.Prefix.ReturnLoReceiver



end

-- source: Tile.Construction.Prefix.ReturnLocalStep
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnLocalStep

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ReturnFaces

open Tile.Construction.Prefix.ReturnReceiver Tile.Construction.Prefix.ReturnLoReceiver

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ReturnFaces

open Tile.Construction.Prefix.ReturnLoReceiver

/-- Complete receiver classification for every semantic native-return edge,
including both sides of the bridge and the successor-state LO seam. -/
theorem station_edge_fibre_defemb0 (s : State) (b : Bool) (e : Edge s b) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out s b e).opposite
      (some (port s b e))={(next s b e).2} := by
  cases e with
  | ordinary i hn hc => exact station_path_fibre_defemb0 s b i hn hc
  | intoBridge i hc => exact station_bridge_in_fibre_defemb0 s b i hc
  | outOfBridge i hc hn => exact station_bridge_out_fibre_defemb0 s b i hc hn
  | toLo i hl =>
      have ho := last_direction_defemb0 (step s b).1 i hl
      have hop : xp.opposite=xm := by decide
      simpa [out,port,next,ho,hop] using station_lo_fibre_defemb0 s b

/-- Semantic LocalStep interface consumed by the actual source-prefix route.
The only geometric side conditions are target freshness and other-face blocking. -/
theorem edge_localStep_defemb0 (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b : Bool) (e : Edge s b) (occupied : Finset (Position 3))
    (hfresh : (next s b e).1 ∉ occupied)
    (hother : ∀ d,d≠out s b e → nbr (current s b e).1 d ∈ occupied ∨ (current s b e).2 d=none)
    (hstrength : 0 < S.glue.strength (port s b e)) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied ⟨current s b e,out s b e,next s b e⟩ := by
  refine ⟨edge_geometry_defemb0 s b e,hfresh,?_,?_⟩
  · change indexedIncoming S _ (current s b e).2 (out s b e)=_
    simp only [indexedIncoming,edge_output_defemb0,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup ((out s b e).opposite,some (port s b e))=
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out s b e).opposite
            (some (port s b e)) := by
      ext t
      rw [PortIndex.mem_lookup_iff_defemb0 _ _ (canonicalIndex_checkB_defemb0 S.tileSet),
          Tile.Construction.Family.Family.mem_fibre_defemb0,hstock]
    rw [hi,station_edge_fibre_defemb0]
  · intro d hd
    rcases hother d hd with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (current s b e).2 d=∅
      rw [indexedIncoming,hn]

open Tile.Construction.Prefix.ReturnOrder

theorem source_next_fresh_defemb0 (s : State) (b : Bool) (base : Finset (Position 3))
    (hb : ∀ q ∈ base,Before q) (k : Fin (Count (step s b).1-1)) :
    (move s b ⟨k.val+1,by have := k.isLt; omega⟩).1 ∉ occupied base (step s b).1 k.val := by
  let j : Fin (Count (step s b).1) := ⟨k.val+1,by have := k.isLt; omega⟩
  have h := next_fresh_defemb0 base (step s b).1 hb j k.val (by change k.val≤k.val+1; omega)
  change (move s b j).1 ∉ occupied base (step s b).1 k.val
  rw [move_position_defemb0 s b j]
  exact h

theorem source_other_occupied_defemb0 (s : State) (b : Bool) (base : Finset (Position 3))
    (hp : parent (step s b).1 (hasTail s) ∈ base)
    (j : Fin (Count (step s b).1)) (hj : j.val<Count (step s b).1-1)
    (d : Direction 3) (hd : d≠outgoing (step s b).1 j) :
    nbr (move s b j).1 d ∈ occupied base (step s b).1 j.val ∨ (move s b j).2 d=none := by
  by_cases hi : d=incoming (step s b).1 (hasTail s) j
  · left
    have h := input_occupied_defemb0 base (step s b).1 (hasTail s) hp j
    simpa only [move_position_defemb0 s b j,hi] using h
  · exact Or.inr (move_other_defemb0 s b j hj d hi hd)

/-- Each adjacent pair of the exact source order has its checked LocalStep.
The entrance supplies its occupied parent and the preceding prefix's geometry. -/
theorem source_localStep_proof_defemb0 (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b : Bool) (base : Finset (Position 3))
    (hb : ∀ q ∈ base,Before q) (hp : parent (step s b).1 (hasTail s) ∈ base)
    (k : Fin (Count (step s b).1-1))
    (hstrength : 0 < S.glue.strength (port s b (edgeAt s b k))) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied base (step s b).1 k.val)
      ⟨move s b ⟨k.val,by have := k.isLt; omega⟩,out s b (edgeAt s b k),
        move s b ⟨k.val+1,by have := k.isLt; omega⟩⟩ := by
  have hf : (next s b (edgeAt s b k)).1 ∉ occupied base (step s b).1 k.val := by
    simpa only [edgeAt_next_defemb0 s b k] using source_next_fresh_defemb0 s b base hb k
  have ho : ∀ d,d≠out s b (edgeAt s b k) →
      nbr (current s b (edgeAt s b k)).1 d ∈ occupied base (step s b).1 k.val ∨
        (current s b (edgeAt s b k)).2 d=none := by
    intro d hd
    have h := source_other_occupied_defemb0 s b base hp
      ⟨k.val,by have := k.isLt; omega⟩ k.isLt d (by simpa only [edgeAt_out_defemb0 s b k] using hd)
    simpa only [edgeAt_current_defemb0 s b k] using h
  have h := edge_localStep_defemb0 S hstock s b (edgeAt s b k)
    (occupied base (step s b).1 k.val) hf ho hstrength
  simpa only [edgeAt_current_defemb0 s b k,edgeAt_next_defemb0 s b k] using h

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreExit

open Tile.Construction.Prefix.ReturnSchedule

end Tile.Construction.Prefix.ReturnLocalStep



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.ReturnLocalStep in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.ReturnPath in
open Tile.Construction.Prefix.ReturnFaces in
open Tile.Construction.Prefix.ReturnReceiver in
open Tile.Construction.Prefix.ReturnPath in
open Tile.Construction.Prefix.ReturnFaces in
open Tile.Construction.Prefix.ReturnOrder in
theorem Tile.Construction.Prefix.ReturnLocalStep.source_localStep_defemb :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b : Bool) (base : Finset (Position 3))
    (hb : ∀ q ∈ base,Before q) (hp : parent (step s b).1 (hasTail s) ∈ base)
    (k : Fin (Count (step s b).1-1))
    (hstrength : 0 < S.glue.strength (port s b (edgeAt s b k))),
    LocalStepOK S (canonicalIndex S.tileSet) (occupied base (step s b).1 k.val)
      ⟨move s b ⟨k.val,by have := k.isLt; omega⟩,out s b (edgeAt s b k),
        move s b ⟨k.val+1,by have := k.isLt; omega⟩⟩ :=
  @Tile.Construction.Prefix.ReturnLocalStep.source_localStep_proof_defemb0
end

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

@[local simp]
theorem mem_expectedPortEntries_iff_defemb1
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff_defemb1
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
      exact (mem_expectedPortEntries_iff_defemb1 tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff_defemb1 tileSet key.1 key.2 tile).mpr hphysical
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
theorem canonicalIndex_checkB_defemb1 (T : Finset (PhysicalTile d Label)) :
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

attribute [local instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre_defemb1 {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

end Family

attribute [local instance] Tile.Construction.Family.Inventory.fintype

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
theorem rawStoreRole_mem_defemb1 (r : StorePathRole) :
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
theorem shiftedStoreRole_mem_defemb1 (r : ShiftedStoreRole) :
    shiftedStoreRoleCell r ∈ Tile.Construction.Prefix.StationShift.shiftedStorePiece true
      (storeRoleInput r).1 (storeRoleInput r).2 := by
  cases r with
  | inl r =>
      apply List.mem_flatMap.mpr
      refine ⟨rawStoreRoleCell r, rawStoreRole_mem_defemb1 r, ?_⟩
      cases hc : rawStoreRoleCell r with
      | mk q t =>
          dsimp only
          split_ifs <;> simp [shiftedStoreRoleCell, storeRoleInput, hc]
  | inr r =>
      apply List.mem_flatMap.mpr
      refine ⟨rawStoreRoleCell r.val, rawStoreRole_mem_defemb1 r.val, ?_⟩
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
theorem rawStore_source_role_defemb1 (s : Tile.Construction.Prefix.State.State) (b : Bool)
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

theorem wrap_noStoreInput_defemb1 (s : State) (t : PhysicalTile 3 Label)
    (h : NoStoreInput t) : NoStoreInput (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, storeKey] using h e
  · exact h e

theorem returnTile_noStoreInput_defemb1 (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoStoreInput (shiftedReturnTile true s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturnTile_noStoreInput_defemb1 (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoStoreInput t) :
    NoStoreInput (nativeReturnTile true s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noStoreInput_defemb1 s t h e

theorem shiftedReturn_source_noStoreInput_defemb1 (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoStoreInput (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noStoreInput_defemb1
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact returnTile_noStoreInput_defemb1 s b i
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact returnTile_noStoreInput_defemb1 s b i

theorem nativeLoTile_noStoreInput_defemb1 (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoStoreInput t) :
    NoStoreInput (nativeLoTile true s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noStoreInput_defemb1 s t h e

theorem shiftedLo_source_noStoreInput_defemb1 (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoStoreInput (nativeLoTile true s b q t) := by
  apply nativeLoTile_noStoreInput_defemb1
  simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro e
  simp only [tile2]
  split_ifs <;> rfl

theorem double_noStoreInput_defemb1 (s : State) (b : Bool) (i : Fin 30) :
    NoStoreInput (doubleTile true s b i) := by
  intro e
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem marker_noStoreInput_defemb1 (s : State) (i : Fin 90) :
    NoStoreInput (markerTile true s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noStoreInput_defemb1 (i : Fin 534) :
    NoStoreInput (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro e
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noStoreInput_defemb1 (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoStoreInput (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noStoreInput_defemb1 (s : State) (b : Bool) :
    NoStoreInput (forkTile true s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

theorem native_source_cases_defemb1 (s : State) (b : Bool)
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
      exact double_noStoreInput_defemb1 s b i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noStoreInput_defemb1 s b q0 t0 hm
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noStoreInput_defemb1 s b q0 t0 hm

theorem station_source_cases_defemb1 (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ StoreOccurrence s b q t ∨ NoStoreInput t := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases_defemb1 s b q t h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noStoreInput_defemb1 (step s b).2 i
    · simp at h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noStoreInput_defemb1 i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noStoreInput_defemb1 s b _ i
  · right; right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noStoreInput_defemb1 s b

theorem reader_xp_noStoreInput_defemb1 (s : State) (b : Bool) (r : Role) :
    (readerTile true s b r xp).bind storeKey=none := by
  cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,storeKey,hs,xm,xp,ym,yp,zm,zp]

theorem wrap_key_defemb1 (s : State) (t : PhysicalTile 3 Label) (e : Direction 3) :
    (wrapNative s t e).bind storeKey=(t e).bind storeKey := by
  unfold wrapNative
  split_ifs
  · cases h : t e <;> simp [h,storeKey]
  · rfl

theorem initialPort_key_defemb1 (s : State) (b : Bool) (k : StoreInitialRole) :
    storeKey (initialPort s b k)=some (true,s,b,initialTag k) := by
  cases k <;> unfold initialPort <;> split_ifs <;> rfl

theorem native_input_key_defemb1 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (e : Direction 3) (v : Parity × State × Bool × StoreTag)
    (h : (nativeStoreTile true s b q t e).bind storeKey=some v) :
    (t e).bind storeKey=some v := by
  unfold nativeStoreTile at h
  split_ifs at h
  · simp at h
  · simp [storeKey] at h
  · simpa only [wrap_key_defemb1] using h

theorem shifted_initial_key_defemb1 (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (k : StoreInitialRole)
    (h : (shiftedStoreTile true s' b' q t (initialFace k)).bind storeKey =
      some (true,s,b,initialTag k)) :
    (t (initialFace k)).bind storeKey=some (true,s,b,initialTag k) := by
  unfold shiftedStoreTile at h
  split_ifs at h
  · cases k <;> simp [storeKey,initialTag] at h
  · cases k <;> simp [storeKey,initialTag] at h
  · exact h

theorem raw_initial_role_defemb1 (s s' : State) (b b' : Bool) (k : StoreInitialRole)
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

theorem normal_initial_unique_defemb1 (s s' : State) (b b' : Bool) (k : StoreInitialRole)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b')
    (hk : (t (initialFace k)).bind storeKey=some (true,s,b,initialTag k)) :
    nativeStoreTile true s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile true s' b' q t) = (initialCell s b k).2 := by
  obtain ⟨a,ha⟩ := rawStore_source_role_defemb1 s' b' q t hr
  have hh : (((rawStoreRoleCell ⟨(s',b'),a⟩).2) (initialFace k)).bind storeKey =
      some (true,s,b,initialTag k) := by rw [ha]; exact hk
  obtain ⟨hs,hb,hrole⟩ := raw_initial_role_defemb1 s s' b b' k a hh
  subst s'; subst b'; subst a
  have hq := congrArg Prod.fst ha
  have ht := congrArg Prod.snd ha
  change (storeInitialCell (s,b) k).1=q at hq
  change (storeInitialCell (s,b) k).2=t at ht
  subst q; subst t
  rfl

theorem store_initial_unique_defemb1 (s s' : State) (b b' : Bool) (k : StoreInitialRole)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t (initialFace k)=some (initialPort s b k)) : t=(initialCell s b k).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,initialPort_key_defemb1] at hk
  have hk1 := native_input_key_defemb1 s' b' q1 t1 (initialFace k) _ hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      cases k <;> simp [storeBridge,tile2,initialFace,xp,ym,yp,zm] at hk1
    · cases hmap
      exact normal_initial_unique_defemb1 s s' b b' k q0 t0 hraw
        (shifted_initial_key_defemb1 s s' b b' q0 t0 k hk1)
  · cases hmap
    exact normal_initial_unique_defemb1 s s' b b' k q0 t0 hraw
      (shifted_initial_key_defemb1 s s' b b' q0 t0 k hk1)

theorem reader_initial_noStoreInput_defemb1 (s : State) (b : Bool) (r : Role)
    (k : StoreInitialRole) : (readerTile true s b r (initialFace k)).bind storeKey=none := by
  cases k with
  | start | second => exact reader_xp_noStoreInput_defemb1 s b r
  | bridgeStart | northCorner =>
    cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
      simp [readerTile,rawTile,storeKey,initialFace,hs,xm,xp,ym,yp,zm,zp]

end Tile.Construction.Prefix.StoreRoute
end


