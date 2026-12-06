-- Prove2me | Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
-- name    : Tile_Construction_Passes_Cbp_MaterialStep_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:45:49.484796+00:00
-- url     : https://prove2.me/theorems/911e0659-152e-5ae1-b3ea-933865fa2225
-- title:
--   Passes.Cbp.MaterialStep and 11 more modules
-- statement:
--   Definition layer of 12 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Delay.IdleRegistration`, `Tile.Construction.Passes.Tdn.IncomingReadCover`, `Tile.Construction.Passes.Out.OutgoingStationChain`, `Tile.Construction.Passes.Delay.FinalStripWriters`, `Tile.Construction.Passes.Out.ReturnRegistration`, `Tile.Construction.Passes.Out.OutgoingStripCover`, `Tile.Construction.Passes.Fup.Registration`, `Tile.Construction.Passes.Fan.Registration`, `Tile.Construction.Passes.Delay.StripWriters`, `Tile.Construction.Passes.Tdm.StripWriters`, `Tile.Construction.Passes.Out.OutgoingEnvelope`, `Tile.Construction.Passes.Cbp.MaterialStep`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_Passes_Out_OutgoingEnvelope_o_step`, `Tile_Construction_Passes_Out_OutgoingEnvelope_o_envelope`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/IdleRegistration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/IncomingReadCover.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/OutgoingStationChain.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/FinalStripWriters.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/ReturnRegistration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/OutgoingStripCover.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/Registration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/Registration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/StripWriters.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/StripWriters.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/OutgoingEnvelope.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/MaterialStep.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_d8.hex_76.Def_Tile_Construction_Tower_OwnerStable_grp
import Definitions.hex_84.hex_fe.Def_Tile_Construction_Passes_Fup_Contact
import Definitions.hex_ea.hex_4c.Def_Tile_Construction_Tower_PredCell
import Theorems.hex_5b.hex_05.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_o_step
import Theorems.hex_a8.hex_6c.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_o_envelope
import Definitions.hex_2e.hex_0b.Def_Tile_Construction_Passes_Fan_Orientation

-- source: Tile.Construction.Passes.Delay.IdleRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.IdleRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

abbrev edgeLabel (mu : Mode) (p : Parity) (phase n : Nat) : Label :=
  .route mu p (.idle phase) (.tailEdge n)

abbrev Away (s : String) : Prop :=
  ∀(mu : Mode)(p : Parity)(phase n : Nat)(r j : Fin 4),
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (edgeLabel mu p phase n)
        r≠Tile.Construction.Labels.SourceSpell.frame s j

abbrev TileAway (t : PhysicalTile 3 String) : Prop :=
  ∀e l,t e=some l→Away l

def heads : List String := ["c43-r1-edge[tail,"]

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

def statePhase (s : DState) : Nat :=
  match s.val with
  | .idle ph => ph.val
  | .output ph _ _ _ => ph.val

abbrev native (run : DelayRun) :=
  Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece run.mode run.parity
      run.key 0 0 run.word.bits.length

abbrev idlePrefix (run : DelayRun) :=
  Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece run.mode run.parity run.key
      (-1+32*(run.word.bits.length : Int)) 0

abbrev prefixLength (run : DelayRun) := (idlePrefix run).length

theorem source_length (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (j : Fin 4) :
    ((SourcePiece.delayIdle run phase key).moves j).length=(native run).length := by
  simp only [SourcePiece.moves,List.length_map,native,key]

def sourceIndex (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (r : Occurrence) (source : r.source=.delayIdle run phase key) : Fin (native run).length :=
  ⟨r.index.val,by
    have h:=congrArg (fun P : SourcePiece=>(P.moves r.frame.turn).length) source
    rw [source_length] at h
    exact lt_of_lt_of_eq r.index.isLt h⟩

open Tile.Construction.Passes.Out.OutgoingPassWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

abbrev tailSegments (run : DelayRun) (m : Nat) :=
  (List.range m).reverse.flatMap fun i =>
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
        run.key
      (decide (i+1=run.word.bits.length)) (-1+32*((i+1 : Nat) : Int)) 0

abbrev tailHead (run : DelayRun) :=
  Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece run.mode run.parity run.key
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
        run.key) (-1) 0

abbrev tailSegment (run : DelayRun) (m : Nat) :=
  Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
      run.key
    (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)) 0

abbrev TailSourceCut (run : DelayRun) (xs : List (PhysicalMove 3 Label)) (n : Nat) : Prop :=
  (∃m pre i, m<run.word.bits.length ∧ i<78 ∧
    xs=pre++tailSegment run m++tailSegments run m++tailHead run ∧
    n=pre.length+i ∧
    pre.getLast?.map Prod.fst=some (pos (-1+32*((m+1 : Nat) : Int)) 8 5)) ∨
  (∃pre i, i<(tailHead run).length ∧ xs=pre++tailHead run ∧
    n=pre.length+i ∧ pre.getLast?.map Prod.fst=some (pos (-1) 8 5))

/-- The two segment flags of tail column `m`: last column of the word, first column. -/
abbrev tailFirst (run : DelayRun) (m : Nat) : Bool := decide (m+1=run.word.bits.length)

abbrev tailFinal (m : Nat) : Bool := decide (m=0)

def tailLastHead : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints
    (-1) 0).length :=
  ⟨50,lt_of_lt_of_eq (by decide : 50<51)
      Tile.Construction.Passes.Delay.HeadGeometry.head_length.symm⟩

abbrev prefixShift (run : DelayRun) := pos (-1+32*(run.word.bits.length : Int)-31) 0 0

end

end Tile.Construction.Passes.Delay.IdleRegistration



end

-- source: Tile.Construction.Passes.Tdn.IncomingReadCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.IndexedWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdn.IndexedWriters

namespace Tile.Construction.Passes.Tdn.IncomingReadGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The original delivered bit, without the Q6 normalization output. -/
def readLocal (context : ReceiverContext code) (column : Fin context.original.bits.length) :
    Position 3 :=
  Tile.Construction.Chain.Chain.cp (column.val : Int)
    (Tile.Construction.Probe.RowReset.posCell (Tile.Construction.Prefix.Q6serGen.readGuard
        (context.original.bits.get column)))

def readSite (context : ReceiverContext code) (column : Fin context.original.bits.length) :
    Position 3 := context.place (readLocal context column)

/-- The exact source spelling of the structural station key at its actual pass. -/
def stationKey (pass : Fin 12) (parity bit : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Tdn.StructJ.spellG
    (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.tag pass
        parity bit) (Tile.Construction.Passes.Tdn.StructJ.keyL parity))

/-- The native key, using the source column, spelling, and outer tile frame. -/
def stationReadMove (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (column : Fin word.bits.length) (turn : Fin 4) : StringMove :=
  (Position.translate (columnOrigin word.bits.length column.val)
      (Tile.Construction.Native.KeyParams.keySourceCell (word.bits.get column)),
    plainTile turn (stationKey pass parity (word.bits.get column)))

end

end Tile.Construction.Passes.Tdn.IncomingReadGeometry

namespace Tile.Construction.Passes.Tdn.IncomingReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Tdn.IncomingReadGeometry

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdn.IncomingReadCover



end

-- source: Tile.Construction.Passes.Out.OutgoingStationChain
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingPassWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A column-station family with its exact source join and entry shape. -/
structure StationFamily (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (L : Nat) where
  st : Fin L → SourcePiece
  notOut : ∀ c, NotOutStation (st c)
  join : ∀ (c : Fin L) (b : SourcePiece), PieceJoin b (st c) → 0 < c.val →
    ∃ c' : Fin L, c'.val + 1 = c.val ∧ b = st c'
  notEntry : ∀ (c : Fin L) (r : Occurrence), r.source = st c → 0 < c.val →
    ¬ IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing r)

end Tile.Construction.Passes.Out.OutgoingStationChain



end

-- source: Tile.Construction.Passes.Delay.FinalStripWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FinalStripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Delay.Generation Tile.Construction.Passes.Delay.GenerationAncestry

/-- Turned-strip local coordinates in the entry frame. -/
def turnedLocal (L : Nat) (q : Position 3) : Position 3 :=
  pos (32 * (L : Int) + 12 + q 1) (32 * (L : Int) - 12 - q 0) (q 2)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The writer obligation of a final DELAY gate. -/
def FinalWriters {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N) (run : DelayRun)
    (context : RunContext) (frame : NativeFrame) : Prop :=
  ∀ need ∈ strip context.word frame, need.kind ≠ .parent →
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (writer : Occurrence),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing writer ∧
      DelayWriter run writer.source ∧
      (∃ old : DelayRun, writer.source.context.kind = .delay old ∧ writer.frame = old.frame) ∧
      writer.position = need.position

end Tile.Construction.Passes.Delay.FinalStripWriters



end

-- source: Tile.Construction.Passes.Out.ReturnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.EntryAncestry (Reg)

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (keyId)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

def btermMoves (word : WordVersion) (side : Fin 4) (odd : Bool) : List StringMove :=
  (bodyM (word.bits.length-1)).map fun m =>
    (m.1,Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (spell side odd .bterm) m.2))

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

def OLast (T : Tower raw n) (word : WordVersion) (side : Fin 4) (odd : Bool)
    (frame : NativeFrame) (j : Nat) : Prop :=
  ∃ (a : history.NonseedOccurrence) (ha : history.rank a < n)
    (r : Occurrence) (col : Fin word.bits.length) (tr : OutColumn side odd word.bits col),
    (T.1 a ha).source = .outgoing r ∧ r.source = .outStation word side odd col tr ∧
    r.frame = frame ∧ col.val = j ∧ r.index.val+1 = (r.source.moves r.frame.turn).length

end

end Tile.Construction.Passes.Out.ReturnRegistration



end

-- source: Tile.Construction.Passes.Out.OutgoingStripCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingStripCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The per-gate geometric obligation, stated on the tower below `N`. -/
def StripWriters {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N) (gate : Occurrence)
    (context : RunContext) (frame : NativeFrame) : Prop :=
  ∀ need ∈ strip context.word frame, need.kind ≠ .parent →
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (writer : Occurrence),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing writer ∧
      writer.source.context = gate.source.context ∧ writer.frame = gate.frame ∧
      writer.position = need.position

end Tile.Construction.Passes.Out.OutgoingStripCover



end

-- source: Tile.Construction.Passes.Fup.Registration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fup.PieceGenerated

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N tileRows

/-- The four original FUP source constructors, with their actual root.
Station sources occur here only to retain earlier-rank input provenance. -/
inductive FupSource (root : Dispatch.Root) : Dispatch.SourcePiece → Prop where
  | station (pass : Fin 9) (c : Fin (root.fupWord pass).bits.length) :
      FupSource root (.fupStation root pass c)
  | pre (pass : Fin 9) : FupSource root (.fupPrefix root pass)
  | segment (pass : Fin 9) (s : Fin (root.fupWord pass).bits.length) :
      FupSource root (.fupSegment root pass s)
  | head (pass : Fin 9) : FupSource root (.fupHead root pass)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- The assigned input recovered at an actual registered FUP node points
at its genuine blocked predecessor. This is propagated through earlier
nodes, instead of evaluating the original input table at every source row. -/
def InputBlocked (root : Dispatch.Root) (r : Dispatch.Occurrence) : Prop :=
  ∃ (k : Nat) (hk : k < 7884) (p : Direction 3),
    r.tile = Tile.Construction.Passes.Fup.Contact.fupTile root.side k ∧
    Tile.Construction.Passes.Fup.Check.predOf k = some p ∧
    nbr r.position (Tile.Construction.Passes.Fup.Contact.R root.side p) ∈
      (AuthSource.dispatch r : AuthSource code hcode hseed).Blk

inductive ReturnSource (root : Dispatch.Root) (pass : Fin 9) : Dispatch.SourcePiece → Prop where
  | pre : ReturnSource root pass (.fupPrefix root pass)
  | segment (s : Fin (root.fupWord pass).bits.length) :
      ReturnSource root pass (.fupSegment root pass s)
  | head : ReturnSource root pass (.fupHead root pass)

def returnEntries : Dispatch.SourcePiece → List Entry
  | .fupPrefix root pass => Tile.Construction.Passes.Fup.RouteTables.prefixTable pass
                              (root.fupParity pass)
  | .fupSegment root pass s => Tile.Construction.Passes.Fup.RouteTables.segTable pass
      (root.fupParity pass) (decide (s.val = 0))
  | .fupHead root pass => Tile.Construction.Passes.Fup.RouteTables.headTable pass
                              (root.fupParity pass)
  | _ => []

def returnOffset : Dispatch.SourcePiece → Position 3
  | .fupPrefix root pass => columnOrigin (root.fupWord pass).bits.length
      ((root.fupWord pass).bits.length-1)
  | .fupSegment root pass s => (Tile.Construction.Passes.Fup.Route.routeDriver pass
                                  (root.fupParity pass)).origin
      ((root.fupWord pass).bits.length-1-s.val)
  | _ => 0

def returnBlockers : Dispatch.SourcePiece → List Cell
  | .fupPrefix .. => [((31 : Int),1,0),((31 : Int),8,6)]
  | .fupSegment root pass s => [((31 : Int),8,5),
      if s.val+1 = (root.fupWord pass).bits.length then ((-1 : Int),8,4) else ((-1 : Int),8,6)]
  | .fupHead .. => [((-1 : Int),8,5)]
  | _ => []

def returnExit : Dispatch.SourcePiece → List Entry
  | .fupPrefix root pass => [Tile.Construction.Passes.Fup.RouteTables.prefixExit pass
      (root.fupParity pass)]
  | .fupSegment root pass s => [Tile.Construction.Passes.Fup.RouteTables.segExit pass
      (root.fupParity pass)
      (decide (s.val+1 = (root.fupWord pass).bits.length))]
  | _ => []

/-- The terminal return joins use the original appended exit, with the
next piece's complete first row and its actual source producer. -/
inductive ReturnJoinSource (root : Dispatch.Root) (pass : Fin 9) : Dispatch.SourcePiece → Prop
  | pre : ReturnJoinSource root pass (.fupPrefix root pass)
  | segment (s : Fin (root.fupWord pass).bits.length) :
      ReturnJoinSource root pass (.fupSegment root pass s)

/-- The east flag of FUP segment `s`: the first segment (`s = 0`) is the east one. -/
abbrev eastSegment (s : Nat) : Bool := decide (s = 0)

end

end Tile.Construction.Passes.Fup.Registration



end

-- source: Tile.Construction.Passes.Fan.Registration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fan.RouteComposition (occupiedAfter)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

abbrev FMove := PhysicalMove 3 Tile.Construction.Passes.Fan.Core.Label

/-- Exact native list inside the original `Dispatch.fanReset` renderer. -/
def resetNative (p : Bool) (length : Nat) : List FMove :=
  let x : Int := 32*((length-1 : Nat) : Int)+31
  Tile.Construction.Passes.Fan.Route.tailPiece p x ++
    [(pos x 8 5,Tile.Construction.Passes.Fan.Route.tailForkTile p)] ++
    ((List.range length).reverse.flatMap fun i =>
      Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (i+1 = length)) (i+1))

/-- Only actual same-root stations and reset pieces occur in reset ancestry. -/
inductive ResetAncestor (root : Dispatch.Root) : Dispatch.SourcePiece → Prop
  | station (column : Fin root.fanWord.bits.length) :
      ResetAncestor root (.fanStation root column)
  | reset (live : root.fanFinalState = .done) :
      ResetAncestor root (.fanReset root live)

def nativeSource : Dispatch.SourcePiece → List FMove
  | .fanStation root c =>
      (Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity (root.fanStateAt c.val)
        (root.fanWord.bits[c.val]'c.isLt)).map
        (translateMove (stationOrigin (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity)
          root.fanWord.bits.length c.val))
  | .fanReset root _ => resetNative root.fanParity root.fanWord.bits.length
  | _ => []

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- Assigned-input occupancy is recovered only at actual earlier Tower nodes. -/
def InputBlocked (root : Dispatch.Root) (r : Dispatch.Occurrence) : Prop :=
  ∃ t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock, r.tile = Dispatch.fanTile root.side t ∧
    nbr r.position (Tile.Construction.Family.OwnedFrame.turnJ
        (Tile.Construction.Passes.Fan.String.outerFrame root.side)
      (Tile.Construction.Passes.Fan.Orientation.input t)) ∈
      (AuthSource.dispatch r : AuthSource code hcode hseed).Blk

/-- Each checked local step keeps its own exact reference occupied set.
Only the provenance inclusion grows when source pieces are concatenated. -/
def NativeSteps : Finset (Position 3) → List FMove → Prop
  | _, [] => True
  | _, [_] => True
  | base, current :: next :: rest =>
      (∃ past out, LocalStepOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet) past ⟨current,out,next⟩ ∧
            past ⊆ base) ∧
      NativeSteps (insert current.1 base) (next :: rest)

/-- Exact reference blockers required at the FAN reset entry and all
segment boundaries. Station membership remains symbolic in the column. -/
def resetBase (length : Nat) : Finset (Position 3) :=
  insert (pos (-1) 8 4)
    (((List.range length).flatMap fun (c : Nat) =>
      [pos (32*(c : Int)+31) 8 6,pos (32*(c : Int)+31) 1 0]).toFinset)

attribute [local irreducible] NativeSteps RouteOK
  Tile.Construction.Passes.Fan.Route.lowerPoints Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute
  Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat

def segmentPre (p : Bool) (first : Bool) (j : Nat) : List FMove :=
  Tile.Construction.Passes.Fan.Route.lowerPiece p first (Tile.Construction.Passes.Fan.Route.routeColumn j) ++
    Tile.Construction.Passes.Fan.Route.westRoutePiece p
        (Tile.Construction.Passes.Fan.Route.routeColumn j)

def segmentFork (p : Bool) (j : Nat) : FMove :=
  (pos (Tile.Construction.Passes.Fan.Route.routeColumn j-32) 8 5,
      Tile.Construction.Passes.Fan.Route.middleForkTile p)

def nextLower (p : Bool) (j : Nat) : FMove :=
  translateMove (pos (Tile.Construction.Passes.Fan.Route.routeColumn j-63) 0 0)
    (Tile.Construction.Passes.Fan.MiddleForkLowerStep.nextMiddleFirst p)

def resetSegments (p : Bool) (length count : Nat) : List FMove :=
  (List.range count).reverse.flatMap fun i =>
    Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (i+1 = length)) (i+1)

attribute [local irreducible] resetNative nativeSource

end

end Tile.Construction.Passes.Fan.Registration



end

-- source: Tile.Construction.Passes.Delay.StripWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.Construction.Passes.Out.OutgoingStripCover

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The DELAY station family of one generation. -/
def delayFamily (run : DelayRun) : StationFamily code hcode hseed run.word.bits.length where
  st c := .delayStation run c
  notOut _ := trivial
  join c b h _ := by
    cases h with
    | delayNext _ c' _ column => exact ⟨c', column.symm, rfl⟩
  notEntry c r hr pos := by
    intro h
    simp only [IsEntry, hr] at h
    omega

end Tile.Construction.Passes.Delay.StripWriters



end

-- source: Tile.Construction.Passes.Tdm.StripWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.Construction.Passes.Out.OutgoingStripCover

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The TDM station family of one word, pass, mode and parity. -/
def tdmFamily (word : WordVersion) (pass : Fin 3) (mode parity : Bool) :
    StationFamily code hcode hseed word.bits.length where
  st c := .tdmStation word pass mode parity c
  notOut _ := trivial
  join c b h _ := by
    cases h with
    | tdmNext _ _ _ _ c' _ column => exact ⟨c', column.symm, rfl⟩
  notEntry c r hr pos := by
    intro h
    simp only [IsEntry, hr] at h
    omega

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdm.StripWriters



end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

/-- **The outgoing half** `OutgoingFromDispatch` (consumer 4), from the two W3 statements. -/
def outgoingFromDispatch_of (W3o : Lift1Output) (W3k : Lift1Key) :
    Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch code hcode hseed where
  O := O code hcode hseed
  outgoing_entry := fun _ _ h ha hc => by
    obtain ⟨bay, hb⟩ := o_entry h ha hc
    exact ⟨_, bay, hb⟩
  outgoing_step := fun _ _ e ⟨ρ, bay, h⟩ => ⟨ρ, bay, o_step W3o W3k e h⟩
  outgoing_envelope := fun _ h => o_envelope h

/-- **`OutgoingFromDispatch`** (consumer 4): the static outgoing invariant `O` with its entry,
step and envelope, for every value; no premise. -/
def outgoingFromDispatch : Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch code hcode
    hseed :=
  outgoingFromDispatch_of lift1Output lift1Key

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Passes.Cbp.MaterialStep
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.MaterialStep

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The owner block of a stage. -/
def stageOwner : Stage code → Position 2
  | .receiver context _ => context.receiver
  | .select data => data.word.sender
  | .dispatch root _ => root.word.sender
  | .outgoing context _ => context.word.sender

/-- A source is stage-local (owner `owner`) or outgoing. -/
def LocalOrOutgoing (owner : Position 2) (s : AuthSource code hcode hseed) : Prop :=
  s.owner = owner ∨ ∃ o : Tile.Construction.Passes.Out.OutgoingSource.Occurrence, s = .outgoing o

theorem precedes_root {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {phase : DispatchPhase root}
        {s : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece}
    (h : DispatchPrecedes root phase s) : s.root = root := by
  cases phase <;> cases s <;>
    first
    | exact (h : False).elim
    | exact h.1

theorem fanWriter_root {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {s : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece} (h : FanWriter root s) :
        s.root = root := by
  cases s <;>
    first
    | exact (h : False).elim
    | exact h

/-- The dispatch stage of a piece (the `stage` match of a dispatch source). -/
def dStage : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece → Stage code
  | .cbpStation root phase _ _ | .cbpExtra root phase _ _ | .cbpReturn root phase _ _ =>
      .dispatch root (.cbp phase)
  | .fupStation root pass _ | .fupPrefix root pass | .fupSegment root pass _ | .fupHead root pass =>
      .dispatch root (.fup pass)
  | .fanStation root _ | .fanReset root _ | .fanHead root _ | .fanGate root _ _ =>
      .dispatch root .fan

/-- A dispatch piece at its first column. -/
def dFirst : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece → Prop
  | .cbpStation _ _ c _ | .fupStation _ _ c | .fanStation _ c => c.val = 0
  | _ => False

/-- **HandoffEntry** (OPEN, static handoff geometry): the child of an outgoing handoff edge is
the entry of its run context. -/
def HandoffEntry (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (before after : Tile.Construction.Passes.Out.OutgoingSource.Occurrence),
    Tile.Construction.Passes.Out.OutgoingSource.SourceSuccessor before after →
    before.source.handoff before.frame = some (.outgoing after.source.context after.frame) →
    before.index.val+1 = (before.source.moves before.frame.turn).length →
    after.index.val = 0 →
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after)

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- `s` is the source of an earlier registration. -/
def SeenBefore {c : history.NonseedOccurrence} (prev : Prior history c)
    (s : AuthSource code hcode hseed) : Prop :=
  ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c), (prev a ha).source = s

/-- An actual recipe of a need whose writer and auxiliaries are earlier registered sources. -/
structure SourceCover {c : history.NonseedOccurrence} (prev : Prior history c)
    (target : Stage code) (need : Need) where
  recipe : Recipe code hcode hseed target need
  writer : ∀ s, recipe.writer = some s → SeenBefore prev s
  auxiliary : ∀ s ∈ recipe.auxiliary, SeenBefore prev s

/-- Moving a decorated earlier source to a larger prior with the same earlier registrations. -/
def earlierPrior_mono {p c entry : history.NonseedOccurrence}
    {prevP : Prior history p} {prevC : Prior history c} {owner owner' : Position 2}
    (hpc : history.rank p < history.rank c)
    (hprev : ∀ a (ha : history.rank a < history.rank p),
      prevP a ha = prevC a (lt_trans ha hpc))
    (howner : owner = owner') {he : history.rank entry ≤ history.rank p}
    {s : AuthSource code hcode hseed} (w : EarlierPrior prevP entry he owner s) :
    EarlierPrior prevC entry (le_trans he hpc.le) owner' s where
  occurrence := w.occurrence
  earlier := w.earlier
  source_eq := by
    rw [← hprev w.occurrence (lt_of_lt_of_le w.earlier he)]
    exact w.source_eq
  decoration := by rw [← howner]; exact w.decoration

/-- **Material reuse.** An earlier occurrence's material serves a later one of the same owner:
same entry, recipes and decorations. -/
def materialPrior_mono {p c : history.NonseedOccurrence}
    {prevP : Prior history p} {prevC : Prior history c}
    {regP : AuthRegistration history p} {regC : AuthRegistration history c}
    {target : Stage code} (hpc : history.rank p < history.rank c)
    (hprev : ∀ a (ha : history.rank a < history.rank p),
      prevP a ha = prevC a (lt_trans ha hpc))
    (hp : prevC p hpc = regP) (howner : regP.source.owner = regC.source.owner)
    (m : MaterialPrior prevP regP target) : MaterialPrior prevC regC target := by
  have hat : ∀ a (ha : history.rank a ≤ history.rank p),
      atLE prevC regC a (le_trans ha hpc.le) = atLE prevP regP a ha := by
    intro a ha
    have hac : history.rank a < history.rank c := lt_of_le_of_lt ha hpc
    unfold atLE
    rw [dif_pos hac]
    by_cases hap : history.rank a < history.rank p
    · rw [dif_pos hap]
      exact (hprev a hap).symm
    · have e : a = p := rank_injective (by omega)
      subst e
      rw [dif_neg (Nat.lt_irrefl _)]
      exact hp
  exact {
    entry := m.entry
    at_or_before := le_trans m.at_or_before hpc.le
    sameStage := by rw [hat]; exact m.sameStage
    first := by rw [hat]; exact m.first
    recipe := m.recipe
    realized := fun i => {
      writer := fun s hs => earlierPrior_mono hpc hprev howner ((m.realized i).writer s hs)
      auxiliary := fun s hs => earlierPrior_mono hpc hprev howner
          ((m.realized i).auxiliary s hs) } }

/-- **EntryRecipeCover** (OPEN, the fibre classification of entry needs, the source analysis §4.2):
at a stage entry, every need has an actual recipe whose writer and auxiliaries are earlier
registered sources. -/
def EntryRecipeCover (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source) (raw : RawSkeleton history)
    (n : Nat) (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (reg : AuthRegistration history c),
    EdgeData (raw := raw) (prevOf T c hc) reg →
    (∀ d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence,
        reg.source = .dispatch d →
      SelectedRootBindingPrior (prevOf T c hc) d.source.root) →
    IsEntry reg.source →
    ∀ target, stage reg.source = some target →
    ∀ i : Fin (needs hcode hseed target).length,
      Nonempty (SourceCover (prevOf T c hc) target ((needs hcode hseed target).get i))

end

end Tile.Construction.Passes.Cbp.MaterialStep



end


