-- Prove2me | Definitions.hex_35.hex_42.Def_Tile_Construction_Prefix_StationRoute_part2_emb3
-- name    : Tile_Construction_Prefix_StationRoute_part2_emb3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:36:12.346846+00:00
-- url     : https://prove2.me/theorems/3542f9af-f440-5617-bbb8-262c3f7d175c
-- title:
--   Tile.Construction.Prefix.StationRoute (part 2, embedded part 3 of 5)
-- statement:
--   Embedded part 3 of 5 of the second definition part of module `Tile.Construction.Prefix.StationRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`. Together the five parts contain the proofs of the lemmas that the second definition part cites (copied verbatim from the Lean proofs, every declaration renamed with a `_defemb` suffix, simp attributes and instances made local), in dependency order; each part imports its predecessor.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StationRoute.lean

import Definitions.hex_e8.hex_d9.Def_Tile_Construction_Prefix_StationRoute_part2_emb2
import Definitions.hex_e1.hex_01.Def_Tile_Construction_Prefix_DoubleScheduleCore
import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
import Mathlib.Tactic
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

set_option autoImplicit false

set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

/-- None of the four initial roles lies at the north-shift or native terminal
patch. This normalization is consumed by their source route geometry. -/
theorem initialCell_eq_defemb2 (s : State) (b : Bool) (k : StoreInitialRole) :
    initialCell s b k =
      ((storeInitialCell (s,b) k).1,wrapNative s (storeInitialCell (s,b) k).2) := by
  let q := (storeInitialCell (s,b) k).1
  let y := sourceStoreY (step s b).1
  have hqy : q 1=sourceStartY b := by cases k <;> rfl
  have hlt : q 1+1<y := by rw [hqy]; exact sourceStartY_lt_defemb2 b (step s b).1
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

/-- The dependent run length ends exactly one cell below the source crossing. -/
theorem northRun_height_defemb2 (b w : Bool) :
    sourceStartY b + (northRunCount b w : Int) + 1 = sourceStoreY w := by
  cases b <;> cases w <;> decide

theorem north_raw_below_defemb2 (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    sourceStartY b+1+(i.val : Int)<sourceStoreY (step s b).1 := by
  have hh := northRun_height_defemb2 b (step s b).1
  have hi := i.isLt
  omega

/-- North-run positions are below the shifted crossing, so their coordinates
are unchanged. Only the final output face is patched to the bridge. -/
theorem northCell_position_defemb2 (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    (northCell s b i).1=pos (storeX true) (sourceStartY b+1+(i.val : Int)) 2 := by
  have hi := north_raw_below_defemb2 s b i
  change northShift (sourceStoreY (step s b).1)
    (pos (storeX true) (sourceStartY b+1+(i.val : Int)) 2)=_
  ext a
  fin_cases a <;> simp [northShift,pos,not_le.mpr hi]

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

/-- Compose a source-indexed finite schedule from its adjacent steps and
exact occupied-prefix recurrence. This lemma makes no inventory assumptions. -/
theorem route_ofFn_defemb2 (S : System 3 Label) (index : PortIndex 3 Label)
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
theorem northOccupied_succ_defemb2 (b final : Bool) (j : Nat) :
    northOccupied b final (j+1)=insert (northPos b j) (northOccupied b final j) := by
  simp [northOccupied,Finset.range_add_one,Finset.image_insert,Finset.union_insert]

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
theorem route_join_defemb2 (S : System 3 Label) (index : PortIndex 3 Label)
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

/-- The indexed occupancy recurrence is precisely the fold used by RouteOK. -/
theorem fold_ofFn_defemb2 (n : Nat)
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
theorem route_extend_ofFn_defemb2 (S : System 3 Label) (index : PortIndex 3 Label)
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
    have hf := fold_ofFn_defemb2 n (fun i => move i.castSucc) occupied (by
      intro j hj
      exact ho j (by omega))
    have hlast := hl (Fin.last n) rfl
    have hnext := ho n (by omega)
    rw [List.ofFn_succ'] at hr ⊢
    simp only [List.concat_eq_append,List.append_assoc,List.singleton_append] at hr ⊢
    apply route_join_defemb2 S index (List.ofFn (fun i => move i.castSucc)) (next::tail)
      (move (Fin.last n)) (occupied 0) hr
    rw [hf]
    refine ⟨hlast,?_⟩
    have hlastEq (h : n<n+1) : (⟨n,h⟩ : Fin (n+1))=Fin.last n := by
      apply Fin.ext
      rfl
    simpa only [hnext,hlastEq] using ht

end Tile.Construction.Prefix.StoreComposition



end

-- source: Tile.Construction.Prefix.StoreExit
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreExit

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

/-- The final native store patch selects doubleIn downward on tail stations;
otherwise the original returnPath0 output points east. -/
theorem store_exit_output_defemb2 (s : State) (b : Bool) (k : ExitKind)
    (hk : hasTail s=exitHasTail k) :
    (terminalCell s b .returnPort).2 (exitOut k)=some (exitPort s b k) := by
  cases k <;> simp only [exitHasTail] at hk
  all_goals simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,
    northShift,nativeStoreTile,wrapNative,shiftedStoreTile,storeSite,exitOut,exitPort,
    storeX,tile2,hk,xp,xm,ym,yp,zm,zp,pos]

/-- Both branch targets are adjacent to the same retained source endpoint. -/
theorem store_exit_geometry_defemb2 (s : State) (b : Bool) (k : ExitKind) :
    nbr (terminalCell s b .returnPort).1 (exitOut k)=(exitCell s b k).1 := by
  cases k <;>
    simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,northShift,
      exitOut,exitCell,doubleStartCell,doublePoint,doublePoints,returnStartCell,
      returnPoint,returnPoints,oddReturnPoints,nbr,Direction.step,AxisSign.coefficient,
      xp,zm,pos]
  all_goals
    ext i
    fin_cases i <;> simp [Position.translate]

/-- The actual next source role accepts the selected port on its opposing
face; the no-tail premise preserves the return role's original xm input. -/
theorem store_exit_input_defemb2 (s : State) (b : Bool) (k : ExitKind)
    (hk : hasTail s=exitHasTail k) :
    (exitCell s b k).2 (exitFace k)=some (exitPort s b k) := by
  cases k with
  | tail =>
    change doubleTile true s b 0 zp=some (.doubleIn true s b)
    exact Tile.Construction.Prefix.Tail.double_first_input_defemb2 true s b
  | direct =>
    simp only [exitHasTail] at hk
    simp [exitCell,returnStartCell,nativeReturnTile,wrapNative,shiftedReturnTile,
      returnTile,returnPoint,returnPoints,oddReturnPoints,predecessor,toward,
      exitFace,exitPort,hk,xp,xm,ym,yp,zm,zp]

theorem exitPort_key_defemb2 (s : State) (b : Bool) (k : ExitKind) :
    exitKey (exitPort s b k)=some (true,s,b,k) := by
  cases k <;> rfl

theorem wrap_noExit_defemb2 (s : State) (t : PhysicalTile 3 Label) (h : NoExitInput t) :
    NoExitInput (wrapNative s t) := by
  intro k
  unfold wrapNative
  split_ifs
  · cases ht : t (exitFace k) <;> simp [ht,exitKey]
  · exact h k

theorem reader_noExit_defemb2 (s : State) (b : Bool) (r : Role) :
    NoExitInput (readerTile true s b r) := by
  intro k
  cases k <;> cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,exitFace,exitKey,hs,xm,xp,ym,yp,zm,zp]

theorem rawStore_noExit_defemb2 (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoExitInput (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro k
  cases a with
  | inl a =>
    cases k <;> cases a <;>
      simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,bridgeStartTile,
        northCornerTile,tile2,exitFace,exitKey,xp,xm,ym,yp,zm,zp]
  | inr a =>
    cases a with
    | inl i => cases k <;> simp [rawStoreRoleCell,northRunTile,tile2,exitFace,exitKey,xp,xm,ym,yp,
        zp]
    | inr a =>
      cases k <;> cases a <;>
        simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,oddTerminal,
          tile2,exitFace,exitKey,xp,xm,ym,yp,zm,zp]

theorem shiftedStore_noExit_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoExitInput t) : NoExitInput
        (shiftedStoreTile true s b q t) := by
  intro k
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h k

theorem nativeStore_noExit_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoExitInput t) : NoExitInput
        (nativeStoreTile true s b q t) := by
  intro k
  have hw := wrap_noExit_defemb2 s t h k
  cases k <;> simpa [nativeStoreTile,exitFace,xm,xp,zm,zp] using hw

theorem store_source_noExit_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoExitInput (nativeStoreTile true s b q t) := by
  apply nativeStore_noExit_defemb2
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role_defemb2 s b q0 t0 hr
  have ht : NoExitInput t0 := by simpa only [ha] using rawStore_noExit_defemb2 s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro k
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noExit_defemb2 s b q0 t0 ht
  · cases hm
    exact shiftedStore_noExit_defemb2 s b q0 t0 ht

theorem nativeLo_noExit_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoExitInput t) : NoExitInput (nativeLoTile true s b q t) := by
  intro k
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noExit_defemb2 s t h k

theorem lo_source_noExit_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedLoTail true s b) :
    NoExitInput (nativeLoTile true s b q t) := by
  apply nativeLo_noExit_defemb2
  simp only [shiftedLoTail,↓reduceIte,oddLoTail,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro k
  simp only [tile2]
  split_ifs <;> rfl

theorem marker_noExit_defemb2 (s : State) (i : Fin 90) : NoExitInput (markerTile true s i) := by
  intro k
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noExit_defemb2 (i : Fin 534) :
    NoExitInput (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro k
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noExit_defemb2 (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoExitInput (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro k
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noExit_defemb2 (s : State) (b : Bool) : NoExitInput (forkTile true s b) := by
  intro k
  unfold forkTile
  split_ifs <;> rfl

theorem native_source_cases_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    (∃ i : Fin 30,t=doubleTile true s b i) ∨ ReturnOccurrence s b q t ∨ NoExitInput t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · right; right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noExit_defemb2 s b r
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noExit_defemb2 s b q0 t0 hm
  · left
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact ⟨i,rfl⟩
    · simp at h
  · exact Or.inr (Or.inl (List.mem_map.mp h))
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact lo_source_noExit_defemb2 s b q0 t0 hm

theorem station_source_cases_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    (∃ i : Fin 30,t=doubleTile true s b i) ∨ ReturnOccurrence s b q t ∨ NoExitInput t := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases_defemb2 s b q t h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noExit_defemb2 (step s b).2 i
    · simp at h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noExit_defemb2 i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noExit_defemb2 s b _ i
  · right; right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noExit_defemb2 s b

theorem double_tail_unique_defemb2 (s s' : State) (b b' : Bool) (i : Fin 30)
    (hf : doubleTile true s' b' i zp=some (.doubleIn true s b)) :
    doubleTile true s' b' i=(doubleStartCell s b).2 := by
  by_cases hz : i.val=0
  · have hi : i=0 := Fin.ext hz
    subst i
    rw [Tile.Construction.Prefix.Tail.double_first_input_defemb2] at hf
    simp only [Option.some.injEq,Label.doubleIn.injEq,true_and] at hf
    rcases hf with ⟨rfl,rfl⟩
    rfl
  · unfold doubleTile doubleIncoming doubleOutgoing at hf
    split_ifs at hf <;> simp_all

theorem double_no_direct_defemb2 (s s' : State) (b b' : Bool) (i : Fin 30) :
    doubleTile true s' b' i xm ≠ some (exitPort s b .direct) := by
  intro hf
  unfold doubleTile doubleIncoming doubleOutgoing exitPort at hf
  split_ifs at hf <;> simp at hf

theorem normalReturn_no_tail_defemb2 (s s' : State) (b b' : Bool) (q : Position 3)
    (i : Fin (returnPoints true (step s' b').1).length) :
    nativeReturnTile true s' b' q (shiftedReturnTile true s' b' i) zp ≠
      some (.doubleIn true s b) := by
  intro hf
  unfold nativeReturnTile wrapNative shiftedReturnTile returnTile at hf
  split_ifs at hf <;> simp at hf
  all_goals split_ifs at hf <;> simp at hf

theorem bridgeReturn_no_tail_defemb2 (s s' : State) (b b' : Bool) (q : Position 3) :
    nativeReturnTile true s' b' q (returnBridge true s' b').2 zp ≠
      some (.doubleIn true s b) := by
  intro hf
  unfold nativeReturnTile wrapNative returnBridge tile2 at hf
  split_ifs at hf <;> simp at hf
  all_goals split_ifs at hf <;> simp at hf

theorem return_no_tail_defemb2 (s s' : State) (b b' : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hr : ReturnOccurrence s' b' q t) :
    t zp ≠ some (.doubleIn true s b) := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      exact normalReturn_no_tail_defemb2 s s' b b' _ i
    · cases hm
      exact bridgeReturn_no_tail_defemb2 s s' b b' _
  · cases hm
    exact normalReturn_no_tail_defemb2 s s' b b' _ i

/-- Only the first actual double source role accepts the tail branch input
on zp; native store/return patches and all foreign station roles are excluded. -/
theorem station_tail_receiver_unique_defemb2 (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t zp=some (.doubleIn true s b)) : t=(doubleStartCell s b).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases_defemb2 s' b' q t hm with hd | hr | hn
  · obtain ⟨i,rfl⟩ := hd
    exact double_tail_unique_defemb2 s s' b b' i hf
  · exact False.elim (return_no_tail_defemb2 s s' b b' q t hr hf)
  · have h := hn .tail
    change (t zp).bind exitKey=none at h
    rw [hf] at h
    simp [exitKey] at h

theorem nativeReturn_direct_source_defemb2 (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hf : nativeReturnTile true s' b' q t xm=some (exitPort s b .direct)) :
    t xm=some (exitPort s b .direct) := by
  unfold nativeReturnTile at hf
  split_ifs at hf <;> try simp [exitPort] at hf
  unfold wrapNative at hf
  split_ifs at hf
  · cases ht : t xm <;> simp [ht,exitPort] at hf
  · exact hf

theorem return_zero_key_defemb2 (s s' : State) (b b' : Bool)
    (i : Fin (returnPoints true (step s' b').1).length)
    (hk : (returnTile true s' b' i xm).bind exitKey=some (true,s,b,ExitKind.direct)) :
    s'=s ∧ b'=b ∧ i.val=0 := by
  unfold returnTile at hk
  split_ifs at hk
  · by_cases hz : i.val=0
    · simp [exitKey,transition,hz] at hk
      exact ⟨hk.1,hk.2,hz⟩
    · simp [exitKey,hz] at hk
  · simp [exitKey] at hk
  · simp [exitKey] at hk
  · simp at hk

theorem normalReturn_direct_unique_defemb2 (s s' : State) (b b' : Bool)
    (i : Fin (returnPoints true (step s' b').1).length)
    (hf : nativeReturnTile true s' b'
      (northShift (sourceStoreY (step s' b').1)
        (let q := returnPoint true (step s' b').1 i; pos q.1 q.2.1 q.2.2))
      (shiftedReturnTile true s' b' i) xm=some (exitPort s b .direct)) :
    nativeReturnTile true s' b'
      (northShift (sourceStoreY (step s' b').1)
        (let q := returnPoint true (step s' b').1 i; pos q.1 q.2.1 q.2.2))
      (shiftedReturnTile true s' b' i)=(returnStartCell s b).2 := by
  have hraw := nativeReturn_direct_source_defemb2 s s' b b' _ _ hf
  have hshift : shiftedReturnTile true s' b' i xm=returnTile true s' b' i xm := by
    simp [shiftedReturnTile,xm,ym,yp]
  rw [hshift] at hraw
  have hk := congrArg (fun v : Option Label => v.bind exitKey) hraw
  simp only [Option.bind_some,exitPort_key_defemb2] at hk
  obtain ⟨hs,hb,hzero⟩ := return_zero_key_defemb2 s s' b b' i hk
  subst s'; subst b'
  have hi : i=⟨0,return_nonempty (step s b).1⟩ := Fin.ext hzero
  subst i
  rfl

theorem bridgeReturn_no_direct_defemb2 (s s' : State) (b b' : Bool) :
    nativeReturnTile true s' b' (returnBridge true s' b').1 (returnBridge true s' b').2 xm ≠
      some (exitPort s b .direct) := by
  intro hf
  have hraw := nativeReturn_direct_source_defemb2 s s' b b' _ _ hf
  simp [returnBridge,tile2,xm,ym,yp] at hraw

theorem return_direct_unique_defemb2 (s s' : State) (b b' : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hr : ReturnOccurrence s' b' q t)
    (hf : t xm=some (exitPort s b .direct)) : t=(returnStartCell s b).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      exact normalReturn_direct_unique_defemb2 s s' b b' i hf
    · cases hm
      exact False.elim (bridgeReturn_no_direct_defemb2 s s' b b' hf)
  · cases hm
    exact normalReturn_direct_unique_defemb2 s s' b b' i hf

/-- The bare returnPath0 input has only the first native return source role
as its xm receiver in the full odd station stock. -/
theorem station_direct_receiver_unique_defemb2 (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xm=some (exitPort s b .direct)) : t=(returnStartCell s b).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases_defemb2 s' b' q t hm with hd | hr | hn
  · obtain ⟨i,rfl⟩ := hd
    exact False.elim (double_no_direct_defemb2 s s' b b' i hf)
  · exact return_direct_unique_defemb2 s s' b b' q t hr hf
  · have h := hn .direct
    change (t xm).bind exitKey=none at h
    rw [hf] at h
    simp [exitPort_key_defemb2] at h

theorem doubleStart_mem_defemb2 (s : State) (b : Bool) (hs : hasTail s=true) :
    (doubleStartCell s b).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(doubleStartCell s b).1,?_⟩
  have hm : doubleStartCell s b ∈ doublePiece true s b := by
    exact List.mem_map.mpr ⟨0,by simp,rfl⟩
  simp only [stationPiece,nativePiece,hs,↓reduceIte,List.mem_append]
  tauto

/-- The actual first translated return source role is present independently
of the native entrance patch; both entrance fibres use this witness. -/
theorem returnStart_mem_defemb2 (s : State) (b : Bool) :
    (returnStartCell s b).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  let role : ShiftedReturnRole := .inl ⟨(s,b),⟨0,return_nonempty (step s b).1⟩⟩
  have hrole := shiftedReturnRole_mem_defemb2 role
  have hmap : ((returnStartCell s b).1,(returnStartCell s b).2) ∈
      (shiftedReturnPiece true s b).map
        (fun qt => (qt.1,nativeReturnTile true s b qt.1 qt.2)) := by
    refine List.mem_map.mpr ⟨shiftedReturnRoleCell role,hrole,?_⟩
    rfl
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(returnStartCell s b).1,?_⟩
  unfold stationPiece
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  unfold nativePiece
  apply List.mem_append_left
  apply List.mem_append_right
  exact hmap

/-- The source branch predicate supplies a real next tile. Both input fibres
are singletons in the original complete odd station family. -/
theorem station_exit_fibre_defemb2 (s : State) (b : Bool) (k : ExitKind)
    (hk : hasTail s=exitHasTail k) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (exitFace k) (some (exitPort s b k)) =
      {(exitCell s b k).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre_defemb2,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    cases k with
    | tail => exact station_tail_receiver_unique_defemb2 s b t ht hf
    | direct => exact station_direct_receiver_unique_defemb2 s b t ht hf
  · rintro rfl
    refine ⟨?_,store_exit_input_defemb2 s b k hk⟩
    cases k with
    | tail => exact doubleStart_mem_defemb2 s b hk
    | direct => exact returnStart_mem_defemb2 s b

theorem storeEnd_position_defemb2 (s : State) (b : Bool) :
    (terminalCell s b .returnPort).1=pos 2 (sourceStoreY (step s b).1+1) 0 := by
  simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,northShift,pos]

theorem exit_fresh_defemb2 (s : State) (b final : Bool) (k : ExitKind) :
    (exitCell s b k).1 ∉ exitOccupied b final (step s b).1 := by
  rw [←store_exit_geometry_defemb2,storeEnd_position_defemb2]
  generalize (step s b).1=w
  cases k <;> cases b <;> cases final <;> cases w <;> decide

theorem exit_other_faces_defemb2 (s : State) (b final : Bool) (k : ExitKind)
    (hk : hasTail s=exitHasTail k) (e : Direction 3) (he : e ≠ exitOut k) :
    nbr (terminalCell s b .returnPort).1 e ∈ exitOccupied b final (step s b).1 ∨
      (terminalCell s b .returnPort).2 e=none := by
  by_cases hz : e=zp
  · subst e
    left
    rw [storeEnd_position_defemb2]
    generalize (step s b).1=w
    cases b <;> cases final <;> cases w <;> decide
  · right
    cases k <;> simp only [exitHasTail,exitOut] at hk he
    all_goals by_cases hx : e=xp <;> try exact False.elim (he hx)
    all_goals
      simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,northShift,
        nativeStoreTile,wrapNative,shiftedStoreTile,storeSite,storeX,tile2,hk,hz,hx,he,pos]

/-- The actual hasTail split gives both store-exit LocalSteps, with complete
odd-station receiver fibres and the original store-end occupied prefix. -/
theorem store_exit_localStep_defemb2 (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (k : ExitKind)
    (hk : hasTail s=exitHasTail k)
    (hstrength : 0<S.glue.strength (exitPort s b k)) :
    LocalStepOK S (canonicalIndex S.tileSet) (exitOccupied b final (step s b).1)
      ⟨terminalCell s b .returnPort,exitOut k,exitCell s b k⟩ := by
  refine ⟨store_exit_geometry_defemb2 s b k,exit_fresh_defemb2 s b final k,?_,?_⟩
  · change indexedIncoming S _ (terminalCell s b .returnPort).2 (exitOut k)=_
    simp only [indexedIncoming,store_exit_output_defemb2 s b k hk,hstrength,↓reduceIte]
    have hop : (exitOut k).opposite=exitFace k := by cases k <;> decide
    rw [hop]
    have hindex : (canonicalIndex S.tileSet).lookup (exitFace k,some (exitPort s b k)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre (exitFace k)
            (some (exitPort s b k)) := by
      ext t
      rw [PortIndex.mem_lookup_iff_defemb2 _ _ (canonicalIndex_checkB_defemb2 S.tileSet),
          Tile.Construction.Family.Family.mem_fibre_defemb2,hstock]
    rw [hindex,station_exit_fibre_defemb2 s b k hk]
  · intro e he
    rcases exit_other_faces_defemb2 s b final k hk e he with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (terminalCell s b .returnPort).2 e=∅
      rw [indexedIncoming,hn]

end Tile.Construction.Prefix.StoreExit



end

-- source: Tile.Construction.Prefix.DoubleRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.DoubleRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

theorem wrap_noDouble_defemb2 (s : State) (t : PhysicalTile 3 Label) (h : NoDoubleEdge t) :
    NoDoubleEdge (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d <;> simp [ht,doubleKey]
  · exact h d

theorem reader_noDouble_defemb2 (s : State) (b : Bool) (r : Role) :
    NoDoubleEdge (readerTile true s b r) := by
  intro d
  cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,hs,doubleKey] <;> split_ifs <;> simp_all [doubleKey]

theorem rawStore_noDouble_defemb2 (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoDoubleEdge (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,doubleKey] <;> split_ifs <;> simp_all [doubleKey]
  | inr a =>
    cases a with
    | inl i => simp [rawStoreRoleCell,northRunTile,tile2,
                doubleKey]; split_ifs <;> simp_all [doubleKey]
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,doubleKey] <;> split_ifs <;> simp_all [doubleKey]

theorem shiftedStore_noDouble_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoDoubleEdge t) : NoDoubleEdge
        (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

theorem nativeStore_noDouble_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoDoubleEdge t) : NoDoubleEdge
        (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noDouble_defemb2 s t h d

theorem store_source_noDouble_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoDoubleEdge (nativeStoreTile true s b q t) := by
  apply nativeStore_noDouble_defemb2
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role_defemb2 s b q0 t0 hr
  have ht : NoDoubleEdge t0 := by simpa only [ha] using rawStore_noDouble_defemb2 s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noDouble_defemb2 s b q0 t0 ht
  · cases hm
    exact shiftedStore_noDouble_defemb2 s b q0 t0 ht

theorem nativeLo_noDouble_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoDoubleEdge t) : NoDoubleEdge (nativeLoTile true s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noDouble_defemb2 s t h d

theorem lo_source_noDouble_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedLoTail true s b) :
    NoDoubleEdge (nativeLoTile true s b q t) := by
  apply nativeLo_noDouble_defemb2
  simp only [shiftedLoTail,↓reduceIte,oddLoTail,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro d
  simp only [tile2]
  split_ifs <;> rfl

theorem marker_noDouble_defemb2 (s : State) (i : Fin 90) : NoDoubleEdge (markerTile true s i) := by
  intro d
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noDouble_defemb2 (i : Fin 534) :
    NoDoubleEdge (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro d
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noDouble_defemb2 (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoDoubleEdge (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro d
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noDouble_defemb2 (s : State) (b : Bool) : NoDoubleEdge (forkTile true s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

theorem nativeReturn_noDouble_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoDoubleEdge t) :
    NoDoubleEdge (nativeReturnTile true s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noDouble_defemb2 s t h d

theorem return_source_noDouble_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoDoubleEdge (nativeReturnTile true s b q t) := by
  apply nativeReturn_noDouble_defemb2
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  have hn : NoDoubleEdge (shiftedReturnTile true s b i) := by
    intro d
    unfold shiftedReturnTile returnTile
    split_ifs <;> rfl
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact hn
    · cases hm
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact hn

/-- Native source decomposition keeps the optional double roles and excludes
internal double labels from every other actual patched native component. -/
theorem native_source_cases_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    (∃ i : Fin 30,t=doubleTile true s b i) ∨ NoDoubleEdge t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noDouble_defemb2 s b r
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noDouble_defemb2 s b q0 t0 hm
  · left
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact ⟨i,rfl⟩
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact return_source_noDouble_defemb2 s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact lo_source_noDouble_defemb2 s b q0 t0 hm

theorem station_source_cases_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    (∃ i : Fin 30,t=doubleTile true s b i) ∨ NoDoubleEdge t := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases_defemb2 s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noDouble_defemb2 (step s b).2 i
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noDouble_defemb2 i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noDouble_defemb2 s b _ i
  · right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noDouble_defemb2 s b

/-- An internal double-edge occurrence anywhere in the original odd station
stock comes from an actual doublePiece role. No foreign source component can
supply this constructor, even after its final native patch. -/
theorem station_double_source_defemb2 (s : State) (b : Bool) (i : Fin 29)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (hf : t d=some (.doubleEdge true s b i)) :
    ∃ (s' : State) (b' : Bool) (j : Fin 30),t=doubleTile true s' b' j := by
  obtain ⟨s',b',q,hq⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases_defemb2 s' b' q t hq with ⟨j,hj⟩ | hn
  · exact ⟨s',b',j,hj⟩
  · have h := hn d
    rw [hf] at h
    simp [doubleKey] at h

theorem double_edge_occurrence_defemb2 (s s' : State) (b b' : Bool)
    (i : Fin 29) (j : Fin 30) (d : Direction 3)
    (hf : doubleTile true s' b' j d=some (.doubleEdge true s b i)) :
    s'=s ∧ b'=b ∧
      ((j.val=i.val+1 ∧ d=toward
        (doublePoint (sourceStoreY (step s' b').1+1) j)
        (doublePrev (sourceStoreY (step s' b').1+1) j)) ∨
       (j.val=i.val ∧ d=toward
        (doublePoint (sourceStoreY (step s' b').1+1) j)
        (doubleNext (sourceStoreY (step s' b').1+1) j))) := by
  unfold doubleTile at hf
  split_ifs at hf with hin hout
  · unfold doubleIncoming at hf
    split_ifs at hf with hj
    · simp at hf
    · simp only [Option.some.injEq,Label.doubleEdge.injEq,true_and] at hf
      obtain ⟨hs,hb,hi⟩ := hf
      have hv := congrArg Fin.val hi
      exact ⟨hs,hb,Or.inl ⟨by simp only at hv; omega,hin⟩⟩
  · unfold doubleOutgoing at hf
    split_ifs at hf with hj
    · simp only [Option.some.injEq,Label.doubleEdge.injEq,true_and] at hf
      obtain ⟨hs,hb,hi⟩ := hf
      have hv := congrArg Fin.val hi
      exact ⟨hs,hb,Or.inr ⟨hv,hout⟩⟩
    · simp at hf

/-- Receiving on the opposite face removes the emitting occurrence of the
same internal label. Its unique remaining source role is the successor. -/
theorem station_double_receiver_unique_defemb2 (s : State) (b : Bool) (i : Fin 29)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t (edgeOut s b i).opposite=some (.doubleEdge true s b i)) :
    t=doubleTile true s b ⟨i.val+1,by omega⟩ := by
  obtain ⟨s',b',j,rfl⟩ := station_double_source_defemb2 s b i t ht _ hf
  obtain ⟨hs,hb,hj⟩ := double_edge_occurrence_defemb2 s s' b b' i j _ hf
  subst s'
  subst b'
  rcases hj with ⟨hv,hd⟩ | ⟨hv,hd⟩
  · have he : j=(⟨i.val+1,by omega⟩ : Fin 30) := Fin.ext hv
    rw [he]
  · have he : j=(⟨i.val,by omega⟩ : Fin 30) := Fin.ext hv
    rw [he] at hd
    have hi : i.val+1<30 := by omega
    have hout : (edgeOut s b i).opposite=edgeOut s b i := by
      simpa only [doubleNext,hi,↓reduceDIte,edgeOut] using hd
    exact False.elim (Direction.opposite_ne_self _ hout)

end Tile.Construction.Prefix.DoubleRoute



end

-- source: Tile.Construction.Prefix.DoubleSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.DoubleSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.DoubleRoute Tile.Construction.Prefix.StoreExit

open Tile.Construction.Prefix.StoreSchedule Tile.Construction.Prefix.StoreRoute

theorem double_turns_defemb2 (w : Bool) : ∀ i : Fin 30,
    toward (doublePoint (sourceStoreY w+1) i) (doublePrev (sourceStoreY w+1) i) ≠
      toward (doublePoint (sourceStoreY w+1) i) (doubleNext (sourceStoreY w+1) i) := by
  cases w <;> decide

theorem double_reverse_defemb2 (w : Bool) : ∀ i : Fin 29,
    (toward (doublePoint (sourceStoreY w+1) ⟨i.val,by omega⟩)
      (doublePoint (sourceStoreY w+1) ⟨i.val+1,by omega⟩)).opposite =
    toward (doublePoint (sourceStoreY w+1) ⟨i.val+1,by omega⟩)
      (doublePrev (sourceStoreY w+1) ⟨i.val+1,by omega⟩) := by
  cases w <;> decide

/-- Adjacent source roles occupy neighboring lattice points. -/
theorem double_geometry_defemb2 (s : State) (b : Bool) (i : Fin 29) :
    nbr (doubleCell s b ⟨i.val,by omega⟩).1 (edgeOut s b i)=
      (doubleCell s b ⟨i.val+1,by omega⟩).1 := by
  change nbr (doublePos (step s b).1 ⟨i.val,by omega⟩)
    (toward (doublePoint (sourceStoreY (step s b).1+1) ⟨i.val,by omega⟩)
      (doublePoint (sourceStoreY (step s b).1+1) ⟨i.val+1,by omega⟩))=
    doublePos (step s b).1 ⟨i.val+1,by omega⟩
  generalize (step s b).1=w
  revert i
  cases w <;> decide

theorem double_output_defemb2 (s : State) (b : Bool) (i : Fin 29) :
    (doubleCell s b ⟨i.val,by omega⟩).2 (edgeOut s b i)=
      some (.doubleEdge true s b i) := by
  have hi : i.val+1<30 := by omega
  have hn := double_turns_defemb2 (step s b).1 ⟨i.val,by omega⟩
  simp only [doubleNext,hi,↓reduceDIte] at hn
  simp only [doubleCell,doubleTile,edgeOut,Ne.symm hn,↓reduceIte,doubleNext,hi,
    ↓reduceDIte,doubleOutgoing]

theorem double_input_defemb2 (s : State) (b : Bool) (i : Fin 29) :
    (doubleCell s b ⟨i.val+1,by omega⟩).2 (edgeOut s b i).opposite=
      some (.doubleEdge true s b i) := by
  change doubleTile true s b ⟨i.val+1,by omega⟩ _=_
  rw [show (edgeOut s b i).opposite=_ from double_reverse_defemb2 (step s b).1 i]
  simp [doubleTile,doubleIncoming]

theorem double_mem_defemb2 (s : State) (b : Bool) (hs : hasTail s=true) (i : Fin 30) :
    (doubleCell s b i).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(doubleCell s b i).1,?_⟩
  have hm : doubleCell s b i ∈ doublePiece true s b := by
    exact List.mem_map.mpr ⟨i,by simp,rfl⟩
  simp only [stationPiece,nativePiece,hs,↓reduceIte,List.mem_append]
  tauto

/-- The actual station source has exactly the successor receiver at each
internal double edge. The tail predicate supplies that source component. -/
theorem station_double_fibre_defemb2 (s : State) (b : Bool) (hs : hasTail s=true) (i : Fin 29) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (edgeOut s b i).opposite
      (some (.doubleEdge true s b i)) = {(doubleCell s b ⟨i.val+1,by omega⟩).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre_defemb2,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_double_receiver_unique_defemb2 s b i t ht hf
  · rintro rfl
    exact ⟨double_mem_defemb2 s b hs _,double_input_defemb2 s b i⟩

theorem doubleOccupied_succ_defemb2 (b final w : Bool) (n : Nat) (hn : n<30) :
    doubleOccupied b final w (n+1)=
      insert (doublePos w ⟨n,hn⟩) (doubleOccupied b final w n) := by
  have hf : Finset.univ.filter (fun i : Fin 30 => i.val<n+1)=
      insert ⟨n,hn⟩ (Finset.univ.filter (fun i : Fin 30 => i.val<n)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  simp only [doubleOccupied,hf,Finset.image_insert,Finset.union_insert]

/-- All double source positions lie strictly below the store/return plane. -/
theorem double_neg_defemb2 (w : Bool) : ∀ i : Fin 30, (doublePos w i) 2<0 := by
  cases w <;> decide

theorem double_injective_defemb2 (w : Bool) : Function.Injective (doublePos w) := by
  cases w <;> decide

theorem nonneg_insert_defemb2 (o : Finset (Position 3)) (p : Position 3)
    (ho : ∀ q ∈ o,0≤q 2) (hp : 0≤p 2) : ∀ q ∈ insert p o,0≤q 2 := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact hp
  · exact ho q hq

theorem nonneg_fold_defemb2 {α : Type} (xs : List α) (f : α → Position 3)
    (o : Finset (Position 3)) (ho : ∀ q ∈ o,0≤q 2) (hf : ∀ a,0≤(f a) 2) :
    ∀ q ∈ xs.foldl (fun acc a => insert (f a) acc) o,0≤q 2 := by
  induction xs generalizing o with
  | nil => exact ho
  | cons a xs ih => exact ih _ (nonneg_insert_defemb2 o (f a) ho (hf a))

theorem reader_nonneg_defemb2 (b final : Bool) :
    ∀ q ∈ insert (readerPos b .branchLow) (entryOccupied b final),0≤q 2 := by
  have hr : ∀ r,0≤(readerPos b r) 2 := by
    intro r
    cases r <;> cases b <;> decide
  have hb : ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final,0≤q 2 := by
    cases b <;> cases final <;>
      simp [Tile.Construction.Prefix.ReaderSchedule.initialOccupied,Finset.forall_mem_insert,pos]
  have hf : ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.occupied b final .back,0≤q 2 := by
    unfold Tile.Construction.Prefix.ReaderSchedule.occupied
    rw [List.foldl_map]
    exact nonneg_fold_defemb2 _ (readerPos b) _ hb hr
  exact nonneg_insert_defemb2 _ _ (nonneg_insert_defemb2 _ _ hf (hr .branchBack)) (hr .branchLow)

theorem north_nonneg_defemb2 (b final : Bool) (n : Nat) :
    ∀ q ∈ northOccupied b final n,0≤q 2 := by
  have hi : ∀ r,0≤(initialPos b r) 2 := by
    intro r
    cases r <;> simp [initialPos,pos]
  have hb : ∀ q ∈ northBaseOccupied b final,0≤q 2 :=
    nonneg_fold_defemb2 initialRoles (initialPos b) _ (reader_nonneg_defemb2 b final) hi
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · exact hb q hq
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    simp [northPos,pos]

theorem doubleBase_nonneg_defemb2 (b final w : Bool) :
    ∀ q ∈ doubleBase b final w, 0≤q 2 := by
  have ht : ∀ r,0≤(terminalPos w r) 2 := by
    intro r
    cases r <;> simp [terminalPos,pos]
  have hb : ∀ q ∈ terminalBaseOccupied b final w,0≤q 2 :=
    nonneg_insert_defemb2 _ _ (north_nonneg_defemb2 b final _) (by simp [pos])
  have hf : ∀ q ∈ terminalOccupied b final w .returnPort,0≤q 2 :=
    nonneg_fold_defemb2 _ (terminalPos w) _ hb ht
  exact nonneg_insert_defemb2 _ _ (nonneg_insert_defemb2 _ _ hf (ht .eastDrop)) (ht .returnPort)

theorem double_fresh_defemb2 (b final w : Bool) (i : Fin 29) :
    doublePos w ⟨i.val+1,by omega⟩ ∉ doubleOccupied b final w i.val := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · have hn := doubleBase_nonneg_defemb2 b final w _ h
    have hz := double_neg_defemb2 w ⟨i.val+1,by omega⟩
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    have hv := congrArg Fin.val (double_injective_defemb2 w he)
    have hjv := (Finset.mem_filter.mp hj).2
    simp only at hv
    omega

theorem double_parent_geometry_defemb2 (w : Bool) : ∀ i : Fin 30,
    nbr (doublePos w i)
      (toward (doublePoint (sourceStoreY w+1) i) (doublePrev (sourceStoreY w+1) i)) =
      if h : i.val=0 then terminalPos w .returnPort
      else doublePos w ⟨i.val-1,by omega⟩ := by
  cases w <;> decide

theorem double_parent_mem_defemb2 (b final w : Bool) (i : Fin 30) :
    nbr (doublePos w i)
      (toward (doublePoint (sourceStoreY w+1) i) (doublePrev (sourceStoreY w+1) i)) ∈
      doubleOccupied b final w i.val := by
  rw [double_parent_geometry_defemb2]
  by_cases hi : i.val=0
  · simp [hi,doubleOccupied,doubleBase]
  · simp only [hi,↓reduceDIte,doubleOccupied]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨⟨i.val-1,by omega⟩,?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega

theorem double_other_faces_defemb2 (s : State) (b final : Bool) (i : Fin 29)
    (d : Direction 3) (hd : d≠edgeOut s b i) :
    nbr (doubleCell s b ⟨i.val,by omega⟩).1 d ∈ doubleOccupied b final (step s b).1 i.val ∨
      (doubleCell s b ⟨i.val,by omega⟩).2 d=none := by
  by_cases hp : d=toward (doublePoint (sourceStoreY (step s b).1+1) ⟨i.val,by omega⟩)
      (doublePrev (sourceStoreY (step s b).1+1) ⟨i.val,by omega⟩)
  · left
    rw [hp]
    exact double_parent_mem_defemb2 b final (step s b).1 ⟨i.val,by omega⟩
  · right
    have hi : i.val+1<30 := by omega
    simp only [doubleCell,doubleTile,hp,↓reduceIte,doubleNext,hi,↓reduceDIte]
    exact if_neg hd

/-- Every internal double step uses the exact prior source positions and the
singleton receiver in the full typed odd station stock. -/
theorem double_localStep_defemb2 (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=true) (i : Fin 29)
    (hstrength : 0<S.glue.strength (.doubleEdge true s b i)) :
    LocalStepOK S (canonicalIndex S.tileSet) (doubleOccupied b final (step s b).1 i.val)
      ⟨doubleCell s b ⟨i.val,by omega⟩,edgeOut s b i,doubleCell s b ⟨i.val+1,by omega⟩⟩ := by
  refine ⟨double_geometry_defemb2 s b i,double_fresh_defemb2 b final (step s b).1 i,?_,?_⟩
  · change indexedIncoming S _ (doubleCell s b ⟨i.val,by omega⟩).2 (edgeOut s b i)=_
    simp only [indexedIncoming,double_output_defemb2,hstrength,↓reduceIte]
    have hindex : (canonicalIndex S.tileSet).lookup
        ((edgeOut s b i).opposite,some (.doubleEdge true s b i)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre (edgeOut s b i).opposite
          (some (.doubleEdge true s b i)) := by
      ext t
      rw [PortIndex.mem_lookup_iff_defemb2 _ _ (canonicalIndex_checkB_defemb2 S.tileSet),
          Tile.Construction.Family.Family.mem_fibre_defemb2,hstock]
    rw [hindex,station_double_fibre_defemb2 s b hs i]
  · intro d hd
    rcases double_other_faces_defemb2 s b final i d hd with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (doubleCell s b ⟨i.val,by omega⟩).2 d=∅
      rw [indexedIncoming,hn]

/-- The entire original doublePiece is checked in source index order. Its
last role is retained; the outgoing doubleOut seam is not included here. -/
theorem double_routeOK_defemb2 (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=true)
    (hstrength : ∀ i : Fin 29,0<S.glue.strength (.doubleEdge true s b i)) :
    RouteOK S (canonicalIndex S.tileSet) (doubleOccupied b final (step s b).1 0)
      (List.ofFn (doubleCell s b)) := by
  apply Tile.Construction.Prefix.StoreSchedule.route_ofFn_defemb2 S (canonicalIndex S.tileSet) 30
    (doubleCell s b) (doubleOccupied b final (step s b).1)
  · intro j hj
    let i : Fin 29 := ⟨j,by omega⟩
    exact ⟨edgeOut s b i,double_localStep_defemb2 S hstock s b final hs i (hstrength i)⟩
  · intro j hj
    exact doubleOccupied_succ_defemb2 b final (step s b).1 j hj

end Tile.Construction.Prefix.DoubleSchedule



end

-- source: Tile.Construction.Prefix.DoubleComposition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.DoubleComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreComposition Tile.Construction.Prefix.StoreExit

open Tile.Construction.Prefix.DoubleRoute Tile.Construction.Prefix.DoubleSchedule

theorem initial_position_defemb2 (s : State) (b : Bool) (r : StoreInitialRole) :
    (initialCell s b r).1=initialPos b r := by
  rw [initialCell_eq_defemb2]
  cases r <;> rfl

theorem terminal_position_defemb2 (s : State) (b : Bool) (r : StoreTerminalRole) :
    (terminalCell s b r).1=terminalPos (step s b).1 r := by
  cases r <;> simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,
    terminalPos,Tile.Construction.Prefix.StationShift.northShift,pos]

/-- The strict source store prefix produces precisely the occupancy required
by store_exit_localStep_defemb2, with no extra placements or missing store role. -/
theorem storePrefix_occupied_defemb2 (s : State) (b final : Bool) :
    (storePrefix s b).foldl (fun o m => insert m.1 o)
      (insert (readerPos b .branchLow) (entryOccupied b final)) =
      exitOccupied b final (step s b).1 := by
  have hinit : (initialRoles.map (initialCell s b)).foldl (fun o m => insert m.1 o)
      (insert (readerPos b .branchLow) (entryOccupied b final))=northBaseOccupied b final := by
    simp only [List.foldl_map,initial_position_defemb2]
    rfl
  have hfin : (List.finRange (northRunCount b (step s b).1)).map (northCell s b)=
      List.ofFn (northCell s b) := by
    change (List.ofFn (fun i : Fin (northRunCount b (step s b).1) => i)).map _=_
    rw [List.map_ofFn]
    rfl
  have hn := Tile.Construction.Prefix.StoreComposition.fold_ofFn_defemb2 (northRunCount b (step s b).1)
    (northCell s b) (northOccupied b final) (by
      intro j hj
      rw [northCell_position_defemb2]
      exact northOccupied_succ_defemb2 b final j)
  have hzero : northOccupied b final 0=northBaseOccupied b final := by
    simp [northOccupied]
  rw [hzero] at hn
  have hbridge : (bridgeCell s b).1=pos (storeX true) (sourceStoreY (step s b).1) 2 := rfl
  unfold storePrefix
  simp only [List.foldl_append,hinit,hfin,hn,List.foldl_cons,List.foldl_nil,hbridge,List.foldl_map,
    terminal_position_defemb2]
  rfl

theorem storePrefix_endpoint_defemb2 (s : State) (b : Bool) :
    storePrefix s b ++ [terminalCell s b .returnPort] =
      initialRoles.map (initialCell s b) ++
        (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
        [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
  simp [storePrefix,terminalRoles,List.append_assoc]

end Tile.Construction.Prefix.DoubleComposition



end

-- source: Tile.Construction.Prefix.ReturnRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreExit

theorem wrap_noTailReturn_defemb2 (s : State) (t : PhysicalTile 3 Label) (h : NoTailReturn t) :
    NoTailReturn (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d <;> simp [ht,tailKey]
  · exact h d

theorem reader_noTailReturn_defemb2 (s : State) (b : Bool) (r : Role) :
    NoTailReturn (readerTile true s b r) := by
  intro d
  cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,hs,tailKey] <;> split_ifs <;> simp_all [tailKey]

theorem rawStore_noTailReturn_defemb2 (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoTailReturn (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,tailKey] <;> split_ifs <;> simp_all [tailKey]
  | inr a =>
    cases a with
    | inl i => simp [rawStoreRoleCell,northRunTile,tile2,tailKey]; split_ifs <;> simp_all [tailKey]
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,tailKey] <;> split_ifs <;> simp_all [tailKey]

theorem shiftedStore_noTailReturn_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoTailReturn t) : NoTailReturn
        (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

theorem nativeStore_noTailReturn_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoTailReturn t) : NoTailReturn
        (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noTailReturn_defemb2 s t h d

theorem store_source_noTailReturn_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoTailReturn (nativeStoreTile true s b q t) := by
  apply nativeStore_noTailReturn_defemb2
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role_defemb2 s b q0 t0 hr
  have ht : NoTailReturn t0 := by simpa only [ha] using rawStore_noTailReturn_defemb2 s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noTailReturn_defemb2 s b q0 t0 ht
  · cases hm
    exact shiftedStore_noTailReturn_defemb2 s b q0 t0 ht

theorem nativeLo_noTailReturn_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoTailReturn t) : NoTailReturn (nativeLoTile true s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noTailReturn_defemb2 s t h d

theorem lo_source_noTailReturn_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedLoTail true s b) :
    NoTailReturn (nativeLoTile true s b q t) := by
  apply nativeLo_noTailReturn_defemb2
  simp only [shiftedLoTail,↓reduceIte,oddLoTail,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro d
  simp only [tile2]
  split_ifs <;> rfl

theorem marker_noTailReturn_defemb2 (s : State) (i : Fin 90) :
    NoTailReturn (markerTile true s i) := by
  intro d
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noTailReturn_defemb2 (i : Fin 534) :
    NoTailReturn (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro d
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noTailReturn_defemb2 (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoTailReturn (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro d
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noTailReturn_defemb2 (s : State) (b : Bool) : NoTailReturn (forkTile true s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

theorem native_source_cases_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    (∃ i : Fin 30,t=doubleTile true s b i) ∨ ReturnOccurrence s b q t ∨ NoTailReturn t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · right; right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noTailReturn_defemb2 s b r
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noTailReturn_defemb2 s b q0 t0 hm
  · left
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact ⟨i,rfl⟩
    · simp at h
  · exact Or.inr (Or.inl (List.mem_map.mp h))
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact lo_source_noTailReturn_defemb2 s b q0 t0 hm

theorem station_source_cases_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    (∃ i : Fin 30,t=doubleTile true s b i) ∨ ReturnOccurrence s b q t ∨ NoTailReturn t := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases_defemb2 s b q t h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noTailReturn_defemb2 (step s b).2 i
    · simp at h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noTailReturn_defemb2 i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noTailReturn_defemb2 s b _ i
  · right; right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noTailReturn_defemb2 s b

theorem shiftedReturn_noTailReturn_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoTailReturn t := by
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  have hn : NoTailReturn (shiftedReturnTile true s b i) := by
    intro d
    unfold shiftedReturnTile returnTile
    split_ifs <;> rfl
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact hn
    · cases hm
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact hn

theorem return_first_index_defemb2 (w : Bool) :
    ∀ i : Fin (returnPoints true w).length,
      northShift (sourceStoreY w)
        (pos (returnPoint true w i).1 (returnPoint true w i).2.1 (returnPoint true w i).2.2)=
          pos 3 (sourceStoreY w+1) 0 → i.val=0 := by
  cases w <;> decide

theorem return_at_start_defemb2 (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s b)
    (hq : q=returnSite s b) :
    nativeReturnTile true s b q t=(returnStartCell s b).2 := by
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  have hn : ∀ (he : (northShift (sourceStoreY (step s b).1)
      (pos (returnPoint true (step s b).1 i).1 (returnPoint true (step s b).1 i).2.1
        (returnPoint true (step s b).1 i).2.2),shiftedReturnTile true s b i)=(q,t)),
      nativeReturnTile true s b q t=(returnStartCell s b).2 := by
    intro he
    cases he
    have hz := return_first_index_defemb2 (step s b).1 i hq
    have hlen : 0<(returnPoints true (step s b).1).length := by omega
    have hei : i=(⟨0,hlen⟩ : Fin (returnPoints true (step s b).1).length) := Fin.ext hz
    subst i
    rfl
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · exact hn hm.symm
    · cases hm
      have hx := congrArg (fun p : Position 3 => p 0) hq
      simp [returnBridge,returnSite,pos] at hx
  · exact hn hm.symm

theorem return_tail_unique_defemb2 (s s' : State) (b b' : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s' b')
    (hf : nativeReturnTile true s' b' q t zm=some (.doubleOut true s b)) :
    nativeReturnTile true s' b' q t=(returnStartCell s b).2 := by
  have hn := wrap_noTailReturn_defemb2 s' t (shiftedReturn_noTailReturn_defemb2 s' b' q t h) zm
  by_cases hs : hasTail s'=true
  · by_cases hq : q=returnSite s' b'
    · have he : s'=s ∧ b'=b := by
        simpa [nativeReturnTile,hs,hq,zm,xm] using hf
      obtain ⟨hss,hbb⟩ := he
      subst s'
      subst b'
      exact return_at_start_defemb2 s b q t h hq
    · have he : wrapNative s' t zm=some (.doubleOut true s b) := by
        simpa [nativeReturnTile,hs,hq,zm,xm] using hf
      rw [he] at hn
      simp [tailKey] at hn
  · have he : wrapNative s' t zm=some (.doubleOut true s b) := by
      simpa [nativeReturnTile,hs,zm,xm] using hf
    rw [he] at hn
    simp [tailKey] at hn

theorem double_no_tail_return_defemb2 (s s' : State) (b b' : Bool) (i : Fin 30)
    (hf : doubleTile true s' b' i zm=some (.doubleOut true s b)) : False := by
  by_cases hi : i.val+1<30
  · unfold doubleTile doubleIncoming doubleOutgoing at hf
    split_ifs at hf <;> simp_all
  · have hv : i.val=29 := by omega
    have he : i=(29 : Fin 30) := Fin.ext hv
    subst i
    simp [doubleTile,doubleIncoming,doubleOutgoing,doublePoint,doublePoints,doublePrev,doubleNext,
      toward,zm,zp] at hf

/-- Only the first actual native-return role accepts the tail doubleOut
label on zm. In particular the double path's own output faces zp instead. -/
theorem station_tail_return_unique_defemb2 (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t zm=some (.doubleOut true s b)) : t=(returnStartCell s b).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases_defemb2 s' b' q t hm with hd | hr | hn
  · obtain ⟨i,rfl⟩ := hd
    exact False.elim (double_no_tail_return_defemb2 s s' b b' i hf)
  · obtain ⟨⟨q0,t0⟩,h0,he⟩ := hr
    cases he
    exact return_tail_unique_defemb2 s s' b b' q0 t0 h0 hf
  · have h := hn zm
    rw [hf] at h
    simp [tailKey] at h

/-- The tail native patch gives the first return role its downward input. -/
theorem return_start_tail_input_defemb2 (s : State) (b : Bool) (hs : hasTail s=true) :
    (returnStartCell s b).2 zm=some (.doubleOut true s b) := by
  cases hw : (step s b).1 <;>
    simp [returnStartCell,returnPoint,returnPoints,oddReturnPoints,northShift,
      nativeReturnTile,returnSite,sourceStoreY,hs,hw,pos,zm,xm]

/-- The complete odd station inventory has a singleton tail-return receiver
on zm; the same source first role is used by the ordinary xm entrance. -/
theorem station_tail_return_fibre_defemb2 (s : State) (b : Bool) (hs : hasTail s=true) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre zm (some (.doubleOut true s b)) =
      {(returnStartCell s b).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre_defemb2,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_tail_return_unique_defemb2 s b t ht hf
  · rintro rfl
    exact ⟨returnStart_mem_defemb2 s b,return_start_tail_input_defemb2 s b hs⟩

end Tile.Construction.Prefix.ReturnRoute



end

-- source: Tile.Construction.Prefix.ReturnSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.StoreSchedule Tile.Construction.Prefix.StoreExit

open Tile.Construction.Prefix.DoubleRoute Tile.Construction.Prefix.DoubleSchedule

open Tile.Construction.Prefix.ReturnRoute

/-- The native return starts east of the completed store, at z=0. -/
theorem return_start_position_defemb2 (s : State) (b : Bool) :
    (returnStartCell s b).1=pos 3 (sourceStoreY (step s b).1+1) 0 := by
  cases hw : (step s b).1 <;>
    simp [returnStartCell,returnPoint,returnPoints,oddReturnPoints,northShift,sourceStoreY,hw,pos]

theorem preserves_insert_defemb2 (P : Position 3 → Prop) (o : Finset (Position 3)) (p : Position 3)
    (ho : ∀ q ∈ o,P q) (hp : P p) : ∀ q ∈ insert p o,P q := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact hp
  · exact ho q hq

theorem preserves_fold_defemb2 {α : Type} (P : Position 3 → Prop)
    (xs : List α) (f : α → Position 3) (o : Finset (Position 3))
    (ho : ∀ q ∈ o,P q) (hf : ∀ a,P (f a)) :
    ∀ q ∈ xs.foldl (fun acc a => insert (f a) acc) o,P q := by
  induction xs generalizing o with
  | nil => exact ho
  | cons a xs ih => exact ih _ (preserves_insert_defemb2 P o (f a) ho (hf a))

theorem reader_before_defemb2 (b final : Bool) :
    ∀ q ∈ insert (readerPos b .branchLow) (entryOccupied b final),BeforeReturn q := by
  have hr : ∀ r,BeforeReturn (readerPos b r) := by
    intro r
    cases r <;> cases b <;> simp [BeforeReturn,readerPos,pos]
  have hb : ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final,
      BeforeReturn q := by
    cases b <;> cases final <;>
      simp [Tile.Construction.Prefix.ReaderSchedule.initialOccupied,BeforeReturn,pos]
  have hf : ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.occupied b final .back,
      BeforeReturn q := by
    unfold Tile.Construction.Prefix.ReaderSchedule.occupied
    rw [List.foldl_map]
    exact preserves_fold_defemb2 BeforeReturn _ (readerPos b) _ hb hr
  exact preserves_insert_defemb2 _ _ _ (preserves_insert_defemb2 _ _ _ hf (hr .branchBack)) (hr .branchLow)

theorem north_before_defemb2 (b final : Bool) (n : Nat) :
    ∀ q ∈ northOccupied b final n,BeforeReturn q := by
  have hi : ∀ r,BeforeReturn (initialPos b r) := by
    intro r
    cases r <;> simp [BeforeReturn,initialPos,pos]
  have hb : ∀ q ∈ northBaseOccupied b final,BeforeReturn q :=
    preserves_fold_defemb2 BeforeReturn initialRoles (initialPos b) _ (reader_before_defemb2 b final) hi
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · exact hb q hq
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    simp [BeforeReturn,northPos,storeX,pos]

theorem doubleBase_before_defemb2 (b final w : Bool) :
    ∀ q ∈ doubleBase b final w,BeforeReturn q := by
  have ht : ∀ r,BeforeReturn (terminalPos w r) := by
    intro r
    cases r <;> simp [BeforeReturn,terminalPos,pos]
  have hb : ∀ q ∈ terminalBaseOccupied b final w,BeforeReturn q :=
    preserves_insert_defemb2 _ _ _ (north_before_defemb2 b final _) (by simp [BeforeReturn,pos,storeX])
  have hf : ∀ q ∈ terminalOccupied b final w .returnPort,BeforeReturn q :=
    preserves_fold_defemb2 BeforeReturn _ (terminalPos w) _ hb ht
  exact preserves_insert_defemb2 _ _ _ (preserves_insert_defemb2 _ _ _ hf (ht .eastDrop)) (ht .returnPort)

theorem double_exit_fresh_defemb2 (s : State) (b final : Bool) :
    (returnStartCell s b).1 ∉ doubleOccupied b final (step s b).1 29 := by
  rw [return_start_position_defemb2]
  intro h
  rcases Finset.mem_union.mp h with h | h
  · have hb := doubleBase_before_defemb2 b final (step s b).1 _ h
    simp [BeforeReturn,pos] at hb
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    have hn := double_neg_defemb2 (step s b).1 i
    rw [he] at hn
    simp [pos] at hn

/-- The last double role reaches the actual first native-return position. -/
theorem double_exit_geometry_defemb2 (s : State) (b : Bool) :
    nbr (doubleCell s b 29).1 zp=(returnStartCell s b).1 := by
  rw [return_start_position_defemb2]
  change nbr (doublePos (step s b).1 29) zp=_
  generalize (step s b).1=w
  cases w <;> decide

theorem double_exit_output_defemb2 (s : State) (b : Bool) :
    (doubleCell s b 29).2 zp=some (.doubleOut true s b) := by
  simp [doubleCell,doubleTile,doubleIncoming,doubleOutgoing,doublePoint,doublePoints,doublePrev,
    doubleNext,toward,zp,zm]

theorem double_exit_other_faces_defemb2 (s : State) (b final : Bool)
    (d : Direction 3) (hd : d≠zp) :
    nbr (doubleCell s b 29).1 d ∈ doubleOccupied b final (step s b).1 29 ∨
      (doubleCell s b 29).2 d=none := by
  by_cases hz : d=zm
  · subst d
    left
    have hg : nbr (doublePos (step s b).1 29) zm=doublePos (step s b).1 28 := by
      generalize (step s b).1=w
      cases w <;> decide
    change nbr (doublePos (step s b).1 29) zm ∈ _
    rw [hg]
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨28,by simp,rfl⟩
  · right
    simp [doubleCell,doubleTile,doubleIncoming,doubleOutgoing,doublePoint,doublePoints,doublePrev,
      doubleNext,toward,hd,hz]

/-- The tail entrance joins the checked double route to the same return
first role used by the ordinary store entrance. -/
theorem double_exit_localStep_defemb2 (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=true)
    (hstrength : 0<S.glue.strength (.doubleOut true s b)) :
    LocalStepOK S (canonicalIndex S.tileSet) (doubleOccupied b final (step s b).1 29)
      ⟨doubleCell s b 29,zp,returnStartCell s b⟩ := by
  refine ⟨double_exit_geometry_defemb2 s b,double_exit_fresh_defemb2 s b final,?_,?_⟩
  · change indexedIncoming S _ (doubleCell s b 29).2 zp=_
    simp only [indexedIncoming,double_exit_output_defemb2,hstrength,↓reduceIte]
    have hop : zp.opposite=zm := by decide
    rw [hop]
    have hindex : (canonicalIndex S.tileSet).lookup (zm,some (.doubleOut true s b)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre zm (some (.doubleOut true s b)) := by
      ext t
      rw [PortIndex.mem_lookup_iff_defemb2 _ _ (canonicalIndex_checkB_defemb2 S.tileSet),
          Tile.Construction.Family.Family.mem_fibre_defemb2,hstock]
    rw [hindex,station_tail_return_fibre_defemb2 s b hs]
  · intro d hd
    rcases double_exit_other_faces_defemb2 s b final d hd with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (doubleCell s b 29).2 d=∅
      rw [indexedIncoming,hn]

end Tile.Construction.Prefix.ReturnSchedule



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

theorem map_ordered_defemb2 {α β : Type} (f : α → β) (w : Bool)
    (path : Fin (returnPoints true w).length → α) (bridge lo : α) (j : Fin (Count w)) :
    f (ordered w path bridge lo j)=ordered w (fun i => f (path i)) (f bridge) (f lo) j := by
  unfold ordered
  split_ifs <;> rfl

/-- Source face patches do not change this geometry projection. -/
theorem move_position_defemb2 (s : State) (b : Bool) (j : Fin (Count (step s b).1)) :
    (move s b j).1=point (step s b).1 j :=
  map_ordered_defemb2 Prod.fst (step s b).1 (pathCell s b) (bridgeCell s b) (loCell s b) j

/-- Adding the current cell advances precisely one source-prefix index. -/
theorem occupied_succ_defemb2 (base : Finset (Position 3)) (w : Bool) (n : Nat) (hn : n<Count w) :
    occupied base w (n+1)=insert (point w ⟨n,hn⟩) (occupied base w n) := by
  have hf : Finset.univ.filter (fun i : Fin (Count w) => i.val<n+1)=
      insert ⟨n,hn⟩ (Finset.univ.filter (fun i : Fin (Count w) => i.val<n)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  simp only [occupied,hf,Finset.image_insert,Finset.union_insert]

end Tile.Construction.Prefix.ReturnOrder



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

open Tile.Construction.Prefix.ReturnReceiver

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ReturnFaces

open Tile.Construction.Prefix.ReturnOrder

/-- The entire shared native-return and patched LO source order is a route.
The preceding store/double prefix supplies the two explicit geometric facts. -/
theorem native_routeOK_defemb2 (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b : Bool) (base : Finset (Position 3))
    (hb : ∀ q ∈ base,Before q) (hp : parent (step s b).1 (hasTail s) ∈ base)
    (hstrength : ∀ l,0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet) base (List.ofFn (move s b)) := by
  have hz : occupied base (step s b).1 0=base := by simp [occupied]
  rw [← hz]
  apply Tile.Construction.Prefix.StoreSchedule.route_ofFn_defemb2 S (canonicalIndex S.tileSet)
    (Count (step s b).1) (move s b) (occupied base (step s b).1)
  · intro j hj
    let k : Fin (Count (step s b).1-1) := ⟨j,by omega⟩
    exact ⟨out s b (edgeAt s b k),source_localStep_defemb S hstock s b base hb hp k (hstrength _)⟩
  · intro j hj
    simpa only [move_position_defemb2] using occupied_succ_defemb2 base (step s b).1 j hj

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreComposition

open Tile.Construction.Prefix.StoreExit Tile.Construction.Prefix.DoubleSchedule

open Tile.Construction.Prefix.DoubleComposition

open Tile.Construction.Prefix.ReturnSchedule

theorem native_head_defemb2 (s : State) (b : Bool) :
    List.ofFn (move s b)=returnStartCell s b ::
      List.ofFn (fun i : Fin (Count (step s b).1-1) => move s b i.succ) := by
  rw [List.ofFn_succ]
  congr 1

theorem store_base_before_defemb2 (b final w : Bool) :
    ∀ q ∈ doubleBase b final w,Before q := by
  intro q hq
  rcases doubleBase_before_defemb2 b final w q hq with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem tail_base_before_defemb2 (b final w : Bool) :
    ∀ q ∈ doubleOccupied b final w 30,Before q := by
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · exact store_base_before_defemb2 b final w q hq
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact Or.inr (Or.inr (double_neg_defemb2 w i))

theorem store_parent_defemb2 (b final w : Bool) : parent w false ∈ doubleBase b final w := by
  change terminalPos w .returnPort ∈ insert (terminalPos w .returnPort) (exitOccupied b final w)
  exact Finset.mem_insert_self _ _

theorem tail_parent_defemb2 (b final w : Bool) : parent w true ∈ doubleOccupied b final w 30 := by
  have hp : parent w true=doublePos w 29 := by cases w <;> rfl
  rw [hp]
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨29,by simp,rfl⟩

theorem direct_continuation_defemb2 (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=false)
    (hstrength : ∀ l,0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (storePrefix s b ++ terminalCell s b .returnPort :: List.ofFn (move s b)) := by
  apply route_join_defemb2
  · rw [storePrefix_endpoint_defemb2]
    exact store_routeOK_defemb S hstock s b final (fun _ => hstrength _) (fun _ => hstrength _)
      (fun _ => hstrength _) (fun _ => hstrength _)
  · rw [storePrefix_occupied_defemb2,native_head_defemb2]
    refine ⟨⟨xp,store_exit_localStep_defemb2 S hstock s b final .direct hs (hstrength _)⟩,?_⟩
    have hr := native_routeOK_defemb2 S hstock s b (doubleBase b final (step s b).1)
      (store_base_before_defemb2 b final (step s b).1) (by rw [hs]; exact store_parent_defemb2 b final (step s b).1)
      hstrength
    rw [native_head_defemb2] at hr
    rw [Tile.Construction.Prefix.DoubleComposition.terminal_position_defemb2]
    exact hr

theorem tail_continuation_defemb2 (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=true)
    (hstrength : ∀ l,0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (storePrefix s b ++ terminalCell s b .returnPort ::
        (List.ofFn (doubleCell s b) ++ List.ofFn (move s b))) := by
  have hd : RouteOK S (canonicalIndex S.tileSet) (doubleOccupied b final (step s b).1 0)
      (List.ofFn (doubleCell s b) ++ List.ofFn (move s b)) := by
    rw [native_head_defemb2]
    apply route_extend_ofFn_defemb2 S (canonicalIndex S.tileSet) 30 (by decide)
      (doubleCell s b) (doubleOccupied b final (step s b).1)
    · intro j hj
      exact doubleOccupied_succ_defemb2 b final (step s b).1 j hj
    · exact double_routeOK_defemb2 S hstock s b final hs (fun _ => hstrength _)
    · intro i hi
      have he : i=29 := Fin.ext (by omega)
      subst i
      exact ⟨zp,double_exit_localStep_defemb2 S hstock s b final hs (hstrength _)⟩
    · have hr := native_routeOK_defemb2 S hstock s b (doubleOccupied b final (step s b).1 30)
        (tail_base_before_defemb2 b final (step s b).1) (by rw [hs]; exact tail_parent_defemb2 b final (step s b).1)
        hstrength
      rw [native_head_defemb2] at hr
      exact hr
  apply route_join_defemb2
  · rw [storePrefix_endpoint_defemb2]
    exact store_routeOK_defemb S hstock s b final (fun _ => hstrength _) (fun _ => hstrength _)
      (fun _ => hstrength _) (fun _ => hstrength _)
  · rw [storePrefix_occupied_defemb2]
    rw [List.ofFn_succ] at hd ⊢
    simp only [List.cons_append] at hd ⊢
    refine ⟨⟨zm,store_exit_localStep_defemb2 S hstock s b final .tail hs (hstrength _)⟩,?_⟩
    rw [Tile.Construction.Prefix.DoubleComposition.terminal_position_defemb2]
    simpa [doubleOccupied,doubleBase] using hd

/-- One hasTail split gives the whole source store-to-return-to-LO continuation.
The tail branch includes all30 double cells and both entrance seams; the direct
branch enters native return immediately. The patched LO remains the endpoint. -/
theorem store_return_routeOK_proof_defemb2 (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hstrength : ∀ l,0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (storePrefix s b ++ terminalCell s b .returnPort ::
        ((if hasTail s then List.ofFn (doubleCell s b) else []) ++ List.ofFn (move s b))) := by
  by_cases hs : hasTail s=true
  · simpa only [hs,if_true] using tail_continuation_defemb2 S hstock s b final hs hstrength
  · have hn : hasTail s=false := Bool.eq_false_iff.mpr hs
    simpa only [hn,Bool.false_eq_true,if_false,List.nil_append] using
      direct_continuation_defemb2 S hstock s b final hn hstrength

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
open Tile.Construction.Prefix.StoreRoute in
open Tile.Construction.Prefix.StoreSchedule in
open Tile.Construction.Prefix.StoreExit in
open Tile.Construction.Prefix.DoubleSchedule in
open Tile.Construction.Prefix.DoubleComposition in
open Tile.Construction.Prefix.ReturnSchedule in
theorem Tile.Construction.Prefix.ReturnLocalStep.store_return_routeOK_defemb :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hstrength : ∀ l,0 < S.glue.strength l),
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (storePrefix s b ++ terminalCell s b .returnPort ::
        ((if hasTail s then List.ofFn (doubleCell s b) else []) ++ List.ofFn (move s b))) :=
  @Tile.Construction.Prefix.ReturnLocalStep.store_return_routeOK_proof_defemb2
end

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

theorem signedStep_injective_defemb3 (a d : Int) :
    Function.Injective
      (fun i : Nat => a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int)) := by
  intro i j h
  by_cases hd : 0 < d <;> simp [hd] at h
  all_goals omega

/-- Every half-open source segment is injective as a list of cells. This is an
affine-coordinate argument and does not enumerate either endpoints or cells. -/
theorem axisSegment_nodup_defemb3 (a b : Pt) : (axisSegment a b).Nodup := by
  dsimp only [axisSegment]
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false]
    refine List.Nodup.map ?_ List.nodup_range
    intro i j h
    exact signedStep_injective_defemb3 a.1 (b.1 - a.1) (congrArg Prod.fst h)
  · simp only [hx, ite_false]
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective_defemb3 a.2.1 (b.2.1 - a.2.1)
        (congrArg (fun q : Pt => q.2.1) h)
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective_defemb3 a.2.2 (b.2.2 - a.2.2)
        (congrArg (fun q : Pt => q.2.2) h)

/-- A separation of segment boxes excludes every shared source cell. -/
theorem axisSegment_disjoint_defemb3 (ab cd : Pt × Pt) (h : SegmentApart ab cd) :
    List.Disjoint (axisSegment ab.1 ab.2) (axisSegment cd.1 cd.2) := by
  apply List.disjoint_left.mpr
  intro q hq hr
  have hq := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hr := axisSegment_inHalfBox cd.1 cd.2 q hr
  unfold InBox at hq hr
  unfold SegmentApart BoxesApart at h
  rcases h with h | h | h | h | h | h <;> omega

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup_defemb3 (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨fun ab _ => axisSegment_nodup_defemb3 ab.1 ab.2,
    h.imp (fun {ab cd} hab => axisSegment_disjoint_defemb3 ab cd hab)⟩

end Tile.Geometry.Segments



end

-- source: Tile.Construction.Prefix.Transition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.State

theorem trigger_iff_defemb3 (s : State) (b : Bool) :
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

theorem symbolStep_normal_defemb3 (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    symbolStep words options p b output cont finish=
      match (options.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => (b,.bad)
      | some w => if h : p.1 ++ [b] ∈ prefixes words then
          ((output w).getD p.1.length b,cont ⟨p.1 ++ [b],h⟩)
        else ((output w).getD p.1.length b,finish w) := rfl

/-- A symbol step fails, extends exactly the observed prefix, or finishes. -/
theorem symbolStep_next_cases_defemb3 (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    (symbolStep words options p b output cont finish).2=.bad ∨
    (∃ h : p.1 ++ [b] ∈ prefixes words,
      (symbolStep words options p b output cont finish).2=cont ⟨p.1 ++ [b],h⟩) ∨
    (∃ w,(symbolStep words options p b output cont finish).2=finish w) := by
  rw [symbolStep_normal_defemb3]
  split
  · exact Or.inl rfl
  · rename_i w hw
    split_ifs with hp
    · exact Or.inr (Or.inl ⟨hp,rfl⟩)
    · exact Or.inr (Or.inr ⟨w,rfl⟩)

theorem emptyBody_ne_entryPrefix_defemb3 : emptyBody ≠ entryPrefix := by
  intro h
  have hv := congrArg Subtype.val h
  simp [emptyBody, entryPrefix] at hv

theorem append_entry_defemb3 (p : List Bool) (b : Bool)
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

theorem symbol_entry_cont_defemb3 {words : Finset Word} {options : List Word}
    {p : Prefix words} {b : Bool} {output : Word → Word}
    {cont : Prefix words → State} {finish : Word → State}
    (hn : (symbolStep words options p b output cont finish).2=.body entryPrefix)
    (hf : ∀ w,finish w≠.body entryPrefix) :
    ∃ h : p.1 ++ [b] ∈ prefixes words,cont ⟨p.1 ++ [b],h⟩=.body entryPrefix := by
  rcases symbolStep_next_cases_defemb3 words options p b output cont finish with he | ⟨hp,he⟩ | ⟨w,he⟩
  · rw [hn] at he; cases he
  · exact ⟨hp,he.symm.trans hn⟩
  · exact False.elim (hf w (he.symm.trans hn))

/-- Only the BODY-prefix continuation can enter the nonempty prefix 000.
The proof splits control constructors and inverts symbolStep; no state census. -/
theorem entry_predecessor_defemb3 (s : State) (b : Bool)
    (hnext : (step s b).2=.body entryPrefix) : isTrigger s b=true := by
  cases s <;> simp only [step] at hnext
  all_goals first
    | (solve | cases b <;> cases hnext)
    | (obtain ⟨hp,he⟩ := symbol_entry_cont_defemb3 hnext (by
         intro w
         first | (solve | simp [emptyBody_ne_entryPrefix_defemb3]) | (split_ifs <;> simp [emptyBody_ne_entryPrefix_defemb3]))
       first
       | (solve | simp [entryPrefix] at he)
       | (simp only [State.body.injEq] at he
          have hv := congrArg Subtype.val he
          obtain ⟨hprefix,hbit⟩ := append_entry_defemb3 _ _ hv
          simp [isTrigger,hprefix,hbit]))

/-- A trigger's actual source transition enters precisely BODY prefix 000. -/
theorem trigger_next_entry_defemb3 (s : State) (b : Bool) (ht : isTrigger s b=true) :
    (step s b).2=.body entryPrefix := by
  obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff_defemb3 s b).mp ht
  simp only [step]
  rw [symbolStep_normal_defemb3]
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
theorem isTrigger_eq_of_next_eq_defemb3 (s s' : State) (b b' : Bool)
    (hn : (step s b).2=(step s' b').2) : isTrigger s b=isTrigger s' b' := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro ht
    apply entry_predecessor_defemb3 s' b'
    rw [← hn]
    exact trigger_next_entry_defemb3 s b ht
  · intro ht
    apply entry_predecessor_defemb3 s b
    rw [hn]
    exact trigger_next_entry_defemb3 s' b' ht

end Tile.Construction.Prefix.ReturnLoTransition



end

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[local simp]
theorem nbr_nbr_opposite_defemb3 (q : Geometry.Position d) (e : Geometry.Direction d) :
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

@[local simp]
theorem mem_expectedPortEntries_iff_defemb3
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff_defemb3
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
      exact (mem_expectedPortEntries_iff_defemb3 tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff_defemb3 tileSet key.1 key.2 tile).mpr hphysical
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
theorem canonicalIndex_checkB_defemb3 (T : Finset (PhysicalTile d Label)) :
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

theorem mem_fibre_defemb3 {F : Family Label} {e : Direction 3} {p : GluePort Label}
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

-- source: Tile.Construction.Prefix.Backwrite
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Backwrite

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

end Tile.Construction.Prefix.Backwrite
end


