-- Prove2me | Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
-- name    : Tile_Construction_Prefix_EvenStationForeign_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T14:39:04.498557+00:00
-- url     : https://prove2.me/theorems/468330da-96dc-4bf6-9bdd-9547289eef91
-- title:
--   Prefix.EvenStationForeign and 6 more modules
-- statement:
--   Definition layer of 7 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Prefix.GuideInterior`, `Tile.Construction.Prefix.GuideFork`, `Tile.Construction.Prefix.NativeSpell`, `Tile.Construction.Prefix.ReaderChainVacancyData`, `Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial`, `Tile.Construction.Prefix.EvenSealContact`, `Tile.Construction.Prefix.EvenStationForeign`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/GuideInterior.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/GuideFork.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/NativeSpell.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderChainVacancyData.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeTailDiagnosticInitialMaterial.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenSealContact.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenStationForeign.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_7d.hex_9e.Def_Tile_Construction_Prefix_PostLoRoute
import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
import Definitions.hex_84.hex_9e.Def_Tile_Construction_Prefix_EvenStationHeads
import Definitions.hex_df.hex_56.Def_Tile_Construction_Prefix_ReaderChainMaterial
import Definitions.hex_fb.hex_01.Def_Tile_Construction_Probe_LedgerChainSeparation

-- source: Tile.Construction.Prefix.GuideInterior
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.GuideInterior

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.PolylineAdjacency Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PostLoRoute

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.ReturnPath

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.OddContinuation

open Tile.Construction.Prefix.ReaderSchedule Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreExit Tile.Construction.Prefix.DoubleSchedule

open Tile.Construction.Prefix.ReturnOrder

/-- The indexed guide edge namespace is absent from all native and detour
source components. The fork uses the separate terminal `.fork` port. -/
def guideEdgeKey : Label → Option Unit
  | .guide true _ (.edge _) => some ()
  | _ => none

def NoGuideEdge (t : PhysicalTile 3 Label) : Prop :=
  ∀ d, (t d).bind guideEdgeKey = none

def BeforeGuide (q : Position 3) : Prop :=
  q 0 ≤ 4 ∨ q = pos 31 1 1 ∨ q = pos 31 2 0

/-- Exactly the post-LO occupied source prefix plus the detour roles that
precede guide role zero in the actual odd station order. -/
def guideBase (s : State) (b final : Bool) : Finset (Position 3) :=
  let loBase := insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 (hasTail s))
  let markerBase := if hasTail s then
    prefixOccupied loBase (markerCell s b) 90 else loBase
  if isTrigger s b then
    prefixOccupied markerBase backwriteCell 534 else markerBase

end Tile.Construction.Prefix.GuideInterior



end

-- source: Tile.Construction.Prefix.GuideFork
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.GuideFork

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.GuideInterior

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PostLoRoute

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.ReturnPath

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.OddContinuation

open Tile.Construction.Prefix.ReaderSchedule Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.DoubleComposition

open Tile.Construction.Prefix.StoreExit Tile.Construction.Prefix.DoubleSchedule

open Tile.Construction.Prefix.ReturnOrder

def guideForkKey : Label → Option Unit
  | .guide true _ .fork => some ()
  | _ => none

def NoGuideFork (t : PhysicalTile 3 Label) : Prop :=
  ∀ d, (t d).bind guideForkKey = none

def forkCell (s : State) (b : Bool) :
    Position 3 × PhysicalTile 3 Label :=
  (pos 31 1 0, forkTile true s b)

/-- A bounded source segment is indexed by its global BACKWRITE ordinal;
only its endpoint arithmetic is specialized when composing eight segments. -/
def backwriteSegment (lo len : Nat) (hbound : lo + len ≤ 534) :
    List (Position 3 × PhysicalTile 3 Label) :=
  List.ofFn (fun i : Fin len => backwriteCell ⟨lo + i.val,by omega⟩)

abbrev BWBase (s : State) (b final : Bool) :
    Finset (Position 3) :=
  insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 false)

abbrev BWOcc (s : State) (b final : Bool) (k : Nat) :
    Finset (Position 3) := prefixOccupied (BWBase s b final) backwriteCell k

def bwStart : Nat → Nat
  | 0 => 0 | 1 => 15 | 2 => 120 | 3 => 191
  | 4 => 267 | 5 => 339 | 6 => 391 | 7 => 457
  | _ => 534

def bwLength : Nat → Nat
  | 0 => 15 | 1 => 105 | 2 => 71 | 3 => 76
  | 4 => 72 | 5 => 52 | 6 => 66 | 7 => 77
  | _ => 0

theorem bwSegment_bound (i : Nat) (hi : i < 8) :
    bwStart i + bwLength i ≤ 534 := by
  interval_cases i <;> decide

def bwSegment (i : Nat) (hi : i < 8) :
    List (Position 3 × PhysicalTile 3 Label) :=
  backwriteSegment (bwStart i) (bwLength i) (bwSegment_bound i hi)

/-- `k` terminal source segments in increasing route order; recursion adds
one earlier segment without expanding the long list. -/
def bwTail : (k : Nat) → k ≤ 8 →
    List (Position 3 × PhysicalTile 3 Label)
  | 0, _ => []
  | k+1, hk => bwSegment (7-k) (by omega) ++ bwTail k (by omega)

def bwGuideTail (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  List.ofFn (guideCell s b) ++ [forkCell s b]

def nativeThroughLo (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  storePrefix s b ++ terminalCell s b .returnPort ::
    ((if hasTail s then List.ofFn (doubleCell s b) else []) ++
      List.ofFn (move s b))

/-- Actual post-LO source order, with exactly one of the two detours. -/
def stationContinuation (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  if hasTail s then
    List.ofFn (markerCell s b) ++ List.ofFn (guideCell s b) ++ [forkCell s b]
  else if isTrigger s b then
    bwTail 8 (by decide) ++ List.ofFn (guideCell s b) ++ [forkCell s b]
  else List.ofFn (guideCell s b) ++ [forkCell s b]

def readerHead (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  ([.lu,.ln,.pb,.bl,.en,.branch,.branchBack] : List Role).map
    fun r => (readerPos b r,readerTile true s b r)

end Tile.Construction.Prefix.GuideFork



end

-- source: Tile.Construction.Prefix.NativeSpell
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.NativeSpell

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.PayloadScale (r5C r5M)

/-- The seed gate's launch label (frame `0`): the odd Q6SER HEAD launch. -/
def loHead : String := "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]"

/-- The reader tile of frame `j`. -/
def readerTile (j : Fin 4) : PhysicalTile 3 String :=
    Tile.Construction.Frames.Frozen.tile j Tile.Construction.Seed.FirstAttach.firstReaderTile

/-- The reader's lower face carries the frame-`j` launch label. -/
theorem readerTile_zm (j : Fin 4) :
    readerTile j Checker.TreeStock.zm = some (Tile.Construction.Family.F0TaggedCore.render
        (loHead, j)) := by
  fin_cases j <;> rfl

/-- **The reader fibre census** (codebook): in the installed inventory, the only tile whose lower
face carries the frame-`j` odd Q6SER HEAD launch label is the frame-`j` reader. -/
def ReaderFibreCensus : Prop :=
  ∀ (j : Fin 4) (t : Tile3 String), t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock →
    t Checker.TreeStock.zm = some (Tile.Construction.Family.F0TaggedCore.render (loHead, j)) → t =
        readerTile j

section Fibre

open Tile.Construction.Model.ServiceInstallLayout (incoming destination readerCell gateCell sideStep)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

theorem tdnGate_zp_false (j : Fin 4) :
    Tile.Construction.Native.KeyData.tdnGate j false Checker.TreeStock.zp =
      some (Tile.Construction.Family.F0TaggedCore.render (loHead, j)) := by
  rw [Tile.Construction.Native.KeyData.tdnGate_zp]
  rfl

end Fibre

end Tile.Construction.Prefix.NativeSpell



end

-- source: Tile.Construction.Prefix.ReaderChainVacancyData
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainVacancy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (q6serDriver)

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity)

open Tile.Construction.Probe.RowLedger (resetNeedAt resetScheduleAt)

open Tile.Construction.Probe.Word (probeWord rowWord val)

open Tile.Construction.Probe.RowReset (posCell pgCells)

open Tile.Construction.Probe.LedgerChainSeparation (frameCell)

open Tile.Construction.Probe.RowsAllCuts (initialVacantReserve)

open Tile.Construction.Prefix.ReaderChainMaterial

/-- Column offsets `d = chain column - station column` at which a Q6SER
geometry `g` touches a CHAIN template (read off the certificate below). -/
def qChainAllow (g : ℕ) : CKind → ℤ → Bool
  | .P, d => decide (d = 0)
  | .HE, d => decide (d = 2)
  | .TC, d => decide (g = 4 ∧ -4 ≤ d ∧ d ≤ -1)
  | .W, d => decide (g = 4 ∧ d = -4)
  | .HS, d => decide ((g = 4 ∧ -2 ≤ d ∧ d ≤ 0) ∨ (5 ≤ g ∧ d = 0))
  | _, _ => false

/-- Contact offsets `d = probe column - station column` with an even-parity
PROBE geometry `pg`; the parity of `pg` is the bit the probe station reads. -/
def qProbeAllow (g pg : ℕ) (d : ℤ) : Bool :=
  decide ((g = 4 ∧ pg % 2 = 0 ∧ d = -3) ∨ (g = 4 ∧ pg % 2 = 1 ∧ -2 ≤ d ∧ d ≤ 0) ∨
    (g = 5 ∧ pg % 2 = 1 ∧ d = 0) ∨ (g = 6 ∧ pg % 2 = 0 ∧ d = 0))

/-- The handoff column check at every offset, cell by cell. -/
abbrev finalFree : Cell → Bool := sepCell (fun _ => true) [frameCell 0 (31, 2, 0)]

/-- Contact offsets with the reset classes of row zero. -/
def qResetAllow (g cls : ℕ) (d : ℤ) : Bool := decide (g = 4 ∧ cls ≤ 2 ∧ d = -4)

/-- The height bound of the next probe generation. -/
abbrev yLow : Cell → Bool := fun c => decide (c.2.1 ≤ 25)

end Tile.Construction.Prefix.ReaderChainVacancy



end

-- source: Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

open Tile.ATAM Tile.Geometry

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.LedgerChainSeparation

open Tile.Construction.Probe.RowsAllCuts

/-- Chain blockers that must already be occupied. -/
def chainBlockerPos (n m : ℕ) : Finset (Position 3) :=
  ((blockers n m).map cellPos).toFinset

/-- Chain route and exposed handoff that must initially be vacant. -/
def chainVacantPos (n m : ℕ) : Finset (Position 3) :=
  ((walkMoves n m ++ [exitMove n m]).map (·.1)).toFinset

/-- All initial occupied requirements used by the chain and row-zero ledger. -/
def initialOccNeed (n m : ℕ) (ds : List Bool) : Finset (Position 3) :=
  (chainBlockerPos n m ∪ initialReadCells n m ds) ∪
    {resetHeadGuard n m ds 0}

/-- All initial vacancy requirements, including the finite future reserve. -/
def initialVacNeed (S : System 3 Label) (n m : ℕ) (ds : List Bool) :
    Finset (Position 3) :=
  chainVacantPos n m ∪ initialVacantReserve S n m ds

end Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial



end

-- source: Tile.Construction.Prefix.EvenSealContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenSealContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

def sealHead : String := "c43-r1-Q6SEAL-even["

def sealHeads : List String := [sealHead]

/-- A label in the even seal namespace. -/
abbrev SealCls (s : String) : Prop := HeadIn sealHeads s

/-- The five catalogue schemas not excluded by a stem grammar. -/
def Residual : Inv.Fam → Prop
  | .z10b _ | .q6e _ | .f _ | .q6eStitch _ | .originSeal _ => True
  | _ => False

abbrev SRole := Tile.Construction.Prefix.Lo3PrefixEven.SealRole

/-- The odd typed seal role with the same faces. -/
def emb : SRole → Tile.Construction.Prefix.SealLN.Role
  | .cap i => .cap ⟨i.val + 1, by have := i.isLt; omega⟩
  | .west i => .west i
  | .head i => .head ⟨i.val, by have := i.isLt; omega⟩
  | .fork => .fork

/-- The physical retained even-seal tile. -/
def sealTile (r : SRole) : PhysicalTile 3 String :=
    Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.gen r

/-- The designated input face of a retained role (the odd typed seal input face). -/
def sealIn (r : SRole) : Direction 3 := Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInF
    (emb r)

/-- The framed retained role. -/
def frameSeal (turn : Fin 4) (r : SRole) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn (sealTile r)

/-- The odd CHAIN role of a retained role. -/
abbrev cr (r : SRole) : Tile.Construction.Passes.Lift.ChainStock.Role := .inr (.inr (emb r))

/-- Wires of the seal interior. -/
def IsSealW : Tile.Construction.Prefix.ProbeTailRouteChainWire.W → Prop
  | .sEdge _ _ | .sFork | .sCont | .sStop => True
  | _ => False

/-- Ports of the seal interior. -/
def SealPort (p : Tile.Construction.Prefix.SealLN.Port) : Prop :=
    IsSealW (Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealW p)

def head5 : String := "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]"

def writer : String := "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]"

/-- A framed retained even-seal role whose designated input is the given face. -/
def SealChild (turn : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ r' : SRole, x = frameSeal turn r' ∧ turnJ turn (sealIn r') = d

end Tile.Construction.Prefix.EvenSealContact



end

-- source: Tile.Construction.Prefix.EvenStationForeign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems)

open Tile.Construction.Prefix.EvenStationHeads

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- No right extension of `m` lies in the even station namespace. -/
def Away (m : String) : Prop := ∀ x, ¬ EvenNs (m ++ x)

/-- The schemas not settled by a stem grammar. -/
def Residual : Inv.Fam → Prop
  | .z10b _ | .q6e _ | .f _ | .q6eStitch _ | .q6d _ => True
  | _ => False

/-- The literal stems of the seed and DROP blocks (`Tile.Construction.Chain.Platform.SD` with the
north stem refined to the odd launch). -/
def SDe : List String :=
  ["c43-word-", "DRP7_Q6SER_PRIVATE:", "c43-r1-DRP7:", "DRP7:", "c43-r1-B0:",
   "c43-r1-north[north17[base,lo[o,"]

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

/-- Stems of the odd working reset, odd return and odd seal. -/
def coreE : List String :=
  ["c43-r1-Q6SER-working-reset[", "c43-r1-reset-start[o,", "c43-r1-Q6SER-direct-return[",
   "c43-r1-Q6SER-periodic-return[", "c43-r1-Q6SEAL-odd["]

end Tile.Construction.Prefix.EvenStationForeign



end


