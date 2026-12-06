-- Prove2me | Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp
-- name    : Tile_Construction_Travel_SourceRegistrationTotal_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:15:45.213071+00:00
-- url     : https://prove2.me/theorems/f447edef-ec43-4cd9-a50a-576980705a20
-- title:
--   Travel.SourceRegistrationTotal and 3 more modules
-- statement:
--   Definition layer of 4 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Travel.TrvStationRegistration`, `Tile.Construction.Travel.HandoffSeams`, `Tile.Construction.Travel.AdjacentConsistent`, `Tile.Construction.Travel.SourceRegistrationTotal`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvStationRegistration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/HandoffSeams.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/AdjacentConsistent.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/SourceRegistrationTotal.lean

/-
DS-SOURCE-REGISTRATION-TOTAL.

Total assembly of the original `Tile.Construction.Tower.BirthStep.SourceRegistration` from the
already-proved group producers.  The TRV route (`.travelRoute`) is the single
remaining group and is exposed as the only explicit input `TrvRouteGroup`,
whose binders are exactly those of DS1's `raw_trv_route_admitted`
(`CX/ds/TASK-TRV-ROUTE-ADMITTED-20261019.md`).  The moment DS1 lands that
theorem, `sourceRegistration_of_trv` applied to it is unconditional.

No new mathematical premise is introduced: every other source class is
discharged by the existing checked producer at its exact original statement.
-/

import Definitions.hex_bd.hex_bf.Def_Tile_Construction_Passes_Out_LiftConsistent
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp

-- source: Tile.Construction.Travel.TrvStationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationRegistration

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The TDM/TRV receiving union keeps genuine launch aliases; its
functionality is the existing source-based cross-family agreement. -/
def TdmTrv (L : String) (d : Direction 3) : Prop :=
  Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm L d ∨ RecvDir L d

namespace SourceGrammar

def NoV (s : String) : Prop := 'V' ∉ s.toList

end SourceGrammar

namespace QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

/-- Literal grammar of the original TRV receiving serializer. LO and guide
fork retain their actual state-name root, which matters for foreign seams. -/
def heads : List String :=
  ["c43-r1-north[north17[base,lo[e,e:kTRV.",
   "c43-r1-north[north17[base,lo[o,o:kTRV.",
   "c43-r1-north[north17[base,ln[", "c43-r1-north[north17[base,bi[",
   "c43-r1-north[north17[base,cp[", "c43-r1-north[north17[base,branch[",
   "c43-r1-north[north17[base,q[", "c43-r1-north[north17[base,d[",
   "c43-r1-north[north17[base,sa[", "c43-r1-north[north17[base,store[",
   "c43-r1-north[north17[base,np[", "c43-r1-north[north17[base,even-jog[",
   "c43-r1-north[north17[base,even-drop[", "c43-r1-north[north17[base,odd-repair[",
   "c43-r1-north[north17[base,return[", "c43-r1-north[north17[bridge,",
   "c43-r1-guide-in[", "c43-r1-edge[guide,",
   "c43-r1-guide-fork[e,TRV.", "c43-r1-guide-fork[o,TRV."]

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

namespace Z10Source

/-- Source grammar refinement of the actual DROP landing port; PRIVATE
prefixes remain arbitrary and are never claimed to omit V. -/
def zheads : List String :=
  ["c43-word-", "DRP7_Q6SER_PRIVATE:", "c43-r1-DRP7:", "DRP7:", "c43-r1-B0:",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER."]

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10Source

end QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

namespace ResetReceiver

open Tile.Construction.Travel.TrvComponentOrient

open Tile.Construction.Family.FOrientCore

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

def heads : List String :=
  ["c43-r1-reset-start[e,TRV", "c43-r1-reset-start[o,TRV"]

end ResetReceiver

namespace SourceRoute

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.Lift1J (LL stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

abbrev stationState (word : WordVersion) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) : State := Engine.stateAt (.travel mode) word.bits col.val

abbrev stationEntries (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) : List Ent :=
  entsT p (word.bits[col.val]'col.isLt)
    (written (stationState word mode col) (word.bits[col.val]'col.isLt))

def previous (pred : Pt) (xs : List Ent) (i : Nat) : Pt :=
  match i with
  | 0 => pred
  | k+1 => ((xs[k]?).map Ent.c).getD pred

def offset (c : Nat) : Position 3 := pos (32*(c : Int)) 0 0

def renderEntry (f : NativeFrame) (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (en : Ent) : StringMove :=
  (Position.translate (offset col.val) (P en.c),
    Tile.Construction.Frames.Frozen.tile f.turn
      (strTile p (stationState word mode col) (word.bits[col.val]'col.isLt) en))

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end SourceRoute

end Tile.Construction.Travel.TrvStationRegistration



end

-- source: Tile.Construction.Travel.HandoffSeams
section

set_option autoImplicit false

namespace Tile.Construction.Travel.HandoffSeams

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp zm zp)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion Engine SourcePiece RunContext StringMove plainTile delayTile columnOrigin)

open Tile.Construction.Intake.DeliveryLinks (Move SLink)

open Tile.Construction.Intake.DeliveryMoves (placed)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

abbrev Key := Tile.Construction.Travel.TrvKey.Key

abbrev TParity := Tile.Construction.Passes.Delay.Control.Parity

/-- The original unmodified source LO tile in each of four receiver classes;
these are complete six-face values, not reconstructed one-face tiles. -/
def originalFirst (p : TParity) (key : Key) (b : Bool) (j : Fin 4) :
    Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String :=
  match Tile.Construction.Travel.TrvKey.receiver key with
  | .trv mu =>
      plainTile j (Tile.Construction.Travel.TrvReader.readerTile p.flip
        (Tile.Construction.Travel.TrvControl.initial mu) b .lu)
  | .delay mu =>
      delayTile j (Tile.Construction.Passes.Delay.Reader.readerTile
        (Tile.Construction.Travel.TrvRoute.delayMode mu) p.flip
        Tile.Construction.Passes.Delay.Control.initial b .lu)
  | .tdm mu =>
      plainTile j (relabel
        (Tile.Construction.Passes.Tdm.StationParents.tdmSpell (0 : Fin 3)
          (Tile.Construction.Travel.TrvRoute.tdmMode mu) p.flip.toBool b)
        (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))
  | .tdn pass =>
      plainTile j (relabel (Tile.Construction.Passes.Tdn.StructJ.spellN pass p.flip.toBool b)
        (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))

/-- A source-relative first-word context identical to travelReceiver's
*outgoing* payload, including DELAY's generation-0 word. -/
def actualNextCtx (w : WordVersion) (p : TParity) (k : Key) (f : NativeFrame) :
    RunContext :=
  match Tile.Construction.Travel.TrvKey.receiver k with
  | .trv mu => ⟨w, .travel p.flip mu⟩
  | .delay mu =>
      let r : Tile.Construction.Passes.Out.OutgoingSource.DelayRun :=
        ⟨w, f, Tile.Construction.Travel.TrvRoute.delayMode mu, p.flip, 0⟩
      ⟨r.word, .delay r⟩
  | .tdm mu =>
      ⟨w, .tdm 0 (Tile.Construction.Travel.TrvRoute.tdmMode mu) p.flip.toBool⟩
  | .tdn j => ⟨w, .tdn j p.flip.toBool⟩

end

end Tile.Construction.Travel.HandoffSeams



end

-- source: Tile.Construction.Travel.AdjacentConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Travel.AdjacentConsistent

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion Engine SourcePiece RunContext NativeFrame bitRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At cK mk0 wTrv)

open Tile.Construction.Travel.Word (stageVal stageWord)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Passes.Lift.Lift1J (Parity Ent Pt)

/-- Fixed original shape bounds, with the actual northShift retained. -/
def station_bounds_check (p : Parity) (b w : Bool) : Bool :=
  (Tile.Construction.Travel.J.entsT p b w).all fun en =>
    decide (-1 ≤ en.c.2.1 ∧ en.c.2.1 ≤ 20 ∧ (16 ≤ en.c.2.1 → en.c.1 ≤ 5) ∧
      en.c ≠ (-1,18,0) ∧
      (en.c.1 = 31 → en.c.2.1 ≤ 3 → en.c = (31,1,0)))

/-- Only the two potentially overlapping vertical bands are compared.
The next read is the old written bit; its written bit remains arbitrary. -/
def station_pair_check (p : Parity) (b w v : Bool) : Bool :=
  ((Tile.Construction.Travel.J.entsT p b w).filter fun a => decide (16 ≤ a.c.2.1)).all fun a =>
    ((Tile.Construction.Travel.J.entsT p.flip w v).filter fun z => decide (z.c.2.1 ≤ 3)).all
        fun z =>
      decide (a.c ≠ (z.c.1,17+z.c.2.1,z.c.2.2))

/-- The actual next-frame y translation in native integer coordinates. -/
def up17 (u : Pt) : Pt := (u.1,17+u.2.1,u.2.2)

open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headCell headPiece segsC)

open Tile.Construction.Family.SelectKeyedRoute (Phase)

open Tile.Construction.Chain.LiftOutBox (sx)

/-- The actual emitted route, with its old reset head and without the prospective LU. -/
def trvCells (m : Nat) : List Pt :=
  headCell m :: Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells m

def rsLeaf (ph : Phase) (delta : ℤ)
    (p : Parity) (b v : Bool) : Bool :=
  ((segC ph).filter fun a => decide (16 ≤ a.2.1)).all fun a =>
    ((Tile.Construction.Travel.J.entsT p b v).filter fun e => decide (e.c.2.1 ≤ 2)).all fun e =>
      decide ((a.1 + 32 * delta - 1, a.2.1, a.2.2) ≠ up17 e.c)

def rsHeadLeaf (p : Parity) (b v : Bool) : Bool :=
  ((headPiece.map Prod.fst).filter fun a => decide (16 ≤ a.2.1)).all fun a =>
    ((Tile.Construction.Travel.J.entsT p b v).filter fun e => decide (e.c.2.1 ≤ 8)).all fun e =>
      decide ((a.1 - 1, a.2.1, a.2.2) ≠ up17 e.c)

/-- Position projection of the original emitted TRAVEL pass. Metadata and
full physical tiles remain in the source list; this projection forgets neither
an emitted cell nor the distinction from the prospective LU. -/
noncomputable def TravelPos (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) :
    List (Position 3) :=
  ((Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap fun P => P.moves turn).map Prod.fst

end Tile.Construction.Travel.AdjacentConsistent



end

-- source: Tile.Construction.Travel.SourceRegistrationTotal
section

set_option autoImplicit false

namespace Tile.Construction.Travel.SourceRegistrationTotal

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The TRV-route group statement: exactly the binders and conclusion of DS1's
`raw_trv_route_admitted` for the original `.travelRoute` source piece.  It is a
temporary reduction interface (never a ledger item) and is discharged by DS1's
endpoint. -/
abbrev TrvRouteGroup (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (hist : SourceHistory code hcode hseed st)
    (raw : RawSkeleton hist) (N : Nat) (T : Tower raw N)
    (c : hist.NonseedOccurrence) (hc : hist.rank c = N)
    (a : hist.NonseedOccurrence) (ha : hist.rank a < hist.rank c)
    (parent : (raw.parent c).atom.ref = .birth (hist.rank a))
    (r : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    (registered : (prevOf T c hc a ha).source = .outgoing r)
    (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState (.travel mode) word.bits) =
          some (.live k))
    (source : r.source = .travelRoute word p mode k live),
    Admitted raw c (prevOf T c hc)

end Tile.Construction.Travel.SourceRegistrationTotal



end


