-- Prove2me | Definitions.hex_89.hex_1d.Def_Tile_Construction_Head_EvenOutRegistration_grp
-- name    : Tile_Construction_Head_EvenOutRegistration_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:19:01.598034+00:00
-- url     : https://prove2.me/theorems/891d514f-9ee9-51e8-8c98-580fa8d0985b
-- title:
--   Head.EvenOutRegistration and 10 more modules
-- statement:
--   Definition layer of 11 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Head.EvenHeadFrameZero`, `Tile.Construction.Head.EvenHeadExtras`, `Tile.Construction.Head.EvenFStem`, `Tile.Construction.Head.ContactOdd`, `Tile.Construction.Head.EvenFTrvDelay`, `Tile.Construction.Head.EvenHeadStation`, `Tile.Construction.Head.EvenFLft`, `Tile.Construction.Head.EvenForeign`, `Tile.Construction.Head.OwnershipOdd`, `Tile.Construction.Head.EvenCbpRegistration`, `Tile.Construction.Head.EvenOutRegistration`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenHeadFrameZero.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenHeadExtras.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenFStem.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/ContactOdd.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenFTrvDelay.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenHeadStation.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenFLft.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenForeign.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/OwnershipOdd.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenCbpRegistration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenOutRegistration.lean

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
import Definitions.hex_7d.hex_39.Def_Tile_Construction_Orientation_CertSelNativeProved

-- source: Tile.Construction.Head.EvenHeadFrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadFrameZero

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory

/-- The exact raw even ordinary-HEAD LN0 output label. -/
def evenHead : String := "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]"

/-- A separating character occurs inside the target's fixed prefix. -/
def Head (l : String) : Prop :=
  ∃ k c, k < evenHead.toList.length ∧ l.toList[k]? = some c ∧
    some c ≠ evenHead.toList[k]?

/-- Face labels of a family all have a character separating them from the even HEAD label. -/
abbrev FaceHead (F : Tile.Construction.Family.Family String) : Prop :=
    F.FaceLabelsIn (fun _ ℓ => Head ℓ)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Tile.Construction.Head.EvenHeadFrameZero



end

-- source: Tile.Construction.Head.EvenHeadExtras
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadExtras

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- The source-primary even HEAD first-reader wire. -/
def q : String := labelSpell (.north (.ln false .head 0))

end Tile.Construction.Head.EvenHeadExtras



end

-- source: Tile.Construction.Head.EvenFStem
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- The actual even ordinary HEAD reader output, before a physical frame tag. -/
def evenHead : String :=
  Tile.Construction.Prefix.Spelling.labelSpell (.north (.ln false .head 0))

/-- A fixed source character differs from the corresponding target character. -/
def Stem (s : String) : Prop :=
  ∃ n x y : Nat,
    (s.toList[n]?).map Char.toNat = some x ∧
    (evenHead.toList[n]?).map Char.toNat = some y ∧ x ≠ y

abbrev Pre := Stem

/-- Some position holds two different characters (both lists defined there). -/
def diffB : List Char → List Char → Bool
  | [], _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => x != y || diffB xs ys

end Tile.Construction.Head.EvenFExclusion



end

-- source: Tile.Construction.Head.ContactOdd
section

set_option autoImplicit false

namespace Tile.Construction.Head.ContactOdd

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

open Tile.Construction.Family.OwnedFrame

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

def receiverBase : PhysicalTile 3 String :=
  physicalSpell (readerTile true .head false .ln)

def receiver (turn : Fin 4) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn receiverBase

def receiverPred (turn : Fin 4) : Direction 3 := turnJ turn xm

end Tile.Construction.Head.ContactOdd



end

-- source: Tile.Construction.Head.EvenFTrvDelay
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Head.EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace SourceRoots

end SourceRoots

namespace FTrv

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

section Shared

end Shared

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FTrv

end Tile.Construction.Head.EvenFExclusion



end

-- source: Tile.Construction.Head.EvenHeadStation
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

attribute [local irreducible] Tile.Construction.Family.Family.stock
    Tile.Construction.Family.Inventory.stock

def query : String := labelSpell (.north (.ln false .head 0))

def receiver : PhysicalTile 3 String :=
  Tile.Construction.Prefix.EvenStation.spellTile (Tile.Construction.Prefix.EvenStation.reader .head
      false .ln)

/-- Keep only the typed LN identity, including an arbitrary tail wrapper. -/
def lnKey : Label → Option (Parity × State × Fin 2)
  | .north (.ln p s i) => some (p,s,i)
  | .downDown l => lnKey l
  | _ => none

def NoLN (t : PhysicalTile 3 Label) : Prop :=
  ∀ e, (t e).bind lnKey = none

def lnStem (s : State) : String :=
  "c43-r1-north[north17[base," ++
    ("ln[" ++ paritySpell false ++ "," ++ stateSpell false s)

end Tile.Construction.Head.EvenHeadStation



end

-- source: Tile.Construction.Head.EvenFLft
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Head.EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Seed.RootedNative (NoStartIn)

namespace FLft

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

/-- A literal with a separated stem in which no LFT1 renaming pattern can start. -/
abbrev LftGood (p : String) : Prop :=
  Pre p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

/-- A constructor head: `h ++ "L"` has a separated stem and no renaming pattern starts inside
`h`. -/
abbrev LHead (h : String) : Prop :=
  Pre (h ++ "L") ∧ NoStartIn h "LFT1.END.LFT1D" ∧ NoStartIn h "LFT1D"

/-- `ℓ` begins with a rename-stable stemmed literal, or it is a constructor head followed by one of
the two names the pass renaming rewrites in place. -/
def LStem (ℓ : String) : Prop :=
  (∃ p rest, LftGood p ∧ ℓ = p ++ rest) ∨
    (∃ h rest, LHead h ∧ ℓ = h ++ ("LFT1.END.LFT1D" ++ rest)) ∨
    (∃ h rest, LHead h ∧ ℓ = h ++ ("LFT1D" ++ rest))

/-- Every present face of `t` carries a label satisfying `P`. -/
def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

/-- Every placed tile of `xs` satisfies `TileIn P`. -/
def AllIn (P : String → Prop) (xs : List Move) : Prop := ∀ x ∈ xs, TileIn P x.2

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLft

end Tile.Construction.Head.EvenFExclusion



end

-- source: Tile.Construction.Head.EvenForeign
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

def headLabel : String := outputLabel false

def ForeignFamily : Tile.Construction.Labels.Inventory.Fam → Prop
  | .f _ | .q6d _ | .q6e _ | .z10b _ => False
  | _ => True

end Tile.Construction.Head.EvenForeign



end

-- source: Tile.Construction.Head.OwnershipOdd
section

set_option autoImplicit false

namespace Tile.Construction.Head.OwnershipOdd

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedSpecial

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

def headLabel : String := outputLabel true

def Dom (u : PhysicalTile 3 String) : Prop := u = base true

/-- A bookkeeping face filter; the consumer below explicitly chooses xp. -/
def Exempt (_u : PhysicalTile 3 String) (e : Direction 3) : Prop := e ≠ xp

end Tile.Construction.Head.OwnershipOdd



end

-- source: Tile.Construction.Head.EvenCbpRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenCbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit SourceSuccessor)

open Tile.Construction.Labels.SelExhaustion (tab srcSys σk)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.Select.Data (occList driver)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem even_data (side : Fin 4) :
    cbpData side false = (tab side).base.data := by
  exact (Tile.Construction.Orientation.CertSelNativeProved.tab_data side).symm

def station (D : Data) (r : Row) : List (PhysicalMove 3 Label) :=
  (D.slots r.b r.bp).map fun x => (x.1,D.tile x.2.1 r)

def route (D : Data) (r : Row) (final : Bool) : List (PhysicalMove 3 Label) :=
  station D r ++ [D.exitMove final (pos 31 1 0) r]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

def physicalMove (side : Fin 4) (f : NativeFrame) (offset : Position 3)
    (m : PhysicalMove 3 Label) : PhysicalMove 3 String :=
  (f.place (Position.translate offset m.1),renderSelect side false m.2)

end

end Tile.Construction.Head.EvenCbpRegistration



end

-- source: Tile.Construction.Head.EvenOutRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenOutRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select.Data (geomB readGuard exitGuard occList)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion OutColumn OutExit Occurrence SourcePiece EntryRef cbpData cbpStationOrigin SourceSuccessor SourceGraph PieceJoin)

open Tile.Construction.Labels.SelExhaustion (tab srcSys σk)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Head.EvenCbpRegistration (even_data station route)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory Tile.Construction.Passes.Delay.DepositRepairStock.E Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

def physicalMove (side : Fin 4) (f : NativeFrame) (offset : Position 3)
    (m : PhysicalMove 3 Label) : PhysicalMove 3 String :=
  (f.place (Position.translate offset m.1),renderSelect side false m.2)

end

end Tile.Construction.Head.EvenOutRegistration



end


