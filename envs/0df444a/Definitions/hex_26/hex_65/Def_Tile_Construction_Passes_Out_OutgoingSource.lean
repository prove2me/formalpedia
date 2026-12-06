-- Prove2me | Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource
-- name    : Tile_Construction_Passes_Out_OutgoingSource
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:18:01.588411+00:00
-- url     : https://prove2.me/theorems/26653cfe-c1a6-5c09-9552-68cca0efebb3
-- title:
--   Tile.Construction.Passes.Out.OutgoingSource
-- statement:
--   Outgoing native source occurrences.
--
--   Definition layer of module `Tile.Construction.Passes.Out.OutgoingSource` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/OutgoingSource.lean

import Definitions.hex_c7.hex_f8.Def_Tile_Construction_Passes_Delay_StationParents_grp
import Definitions.hex_7c.hex_e2.Def_Tile_Construction_Platform_Construction
import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Reindex actual births when a finite dependency schedule is extracted
over an infinite base.  Initial site identities remain literal sites. -/
def EntryRef.reindex (f : Nat → Nat) : EntryRef → EntryRef
  | .seed p => .seed p
  | .birth n => .birth (f n)

theorem EntryRef.reindex_id (ref : EntryRef) : ref.reindex id = ref := by
  cases ref <;> rfl

theorem EntryRef.reindex_comp (f g : Nat → Nat) (ref : EntryRef) :
    ref.reindex (g ∘ f) = (ref.reindex f).reindex g := by
  cases ref <;> rfl

/-- Scheduling changes only the interpretation of the anchor birth rank;
the actual word, sender, job and version data are unchanged. -/
def WordVersion.reindex (f : Nat → Nat) (word : WordVersion) : WordVersion :=
  { word with anchor := word.anchor.reindex f }

theorem WordVersion.reindex_id (word : WordVersion) : word.reindex id = word := by
  cases word with
  | mk sender anchor job version bits => cases anchor <;> rfl

/-- A source control at a column is computed from the retained prefix. -/
def controlAt {State : Type} (delta : State → Bool → Bool × State)
    (initial : State) (word : List Bool) (column : Nat) : State :=
  (bitRun delta initial (word.take column)).2

def Engine.stateAt (m : Engine) (word : List Bool) (column : Nat) : m.State :=
  controlAt m.delta m.initial word column

def Engine.finalState (m : Engine) (word : List Bool) : m.State :=
  (bitRun m.delta m.initial word).2

def CbpStationRole.rawTile (r : CbpStationRole) : Tile.Construction.Select.Select.PTile :=
  (cbpData r.side r.odd).tile r.sourceSlot.2.1 r.row

def CbpStationRole.sourceTile (r : CbpStationRole) : PhysicalTile 3 String :=
  GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell r.side (r.odd,l))
      r.rawTile

def CbpStationRole.fullTile (r : CbpStationRole) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex r.side)
      r.sourceTile

/-- OUT begins at the actual source's `H.out` header index, rather than at
an arbitrary numeric control chosen to fit a physical child. -/
abbrev OutColumn (side : Fin 4) (odd : Bool) (word : List Bool)
    (column : Fin word.length) := CbpColumn side odd 1 word column

/-- The installed renderer for an ordinary frame-zero F source tile.
`plain_frame_tile` below exposes its accepted frozen-frame bridge. -/
def plainTile (j : Fin 4) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t))

def delayTile (j : Fin 4) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    PhysicalTile 3 String :=
  Tile.Construction.Passes.Delay.DepositRepairStock.renderTile j
    (GlueLift.liftTile Tile.Construction.Family.F0DelayTagged.taggedSpell t)

def shiftMoves (v : Position 3) (xs : List StringMove) : List StringMove :=
  xs.map fun m => (Position.translate v m.1,m.2)

/-- The two positioned TDM bridge chains, using the exact native bridge
constructors and the source's -7 shear coordinates. -/
def tdmNorthBridge (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    List StringMove :=
  List.ofFn fun k : Fin 7 =>
    (pos (Tile.Construction.Passes.Tdm.North.storeX p) 13 (2-(k.val : Int)),
      Tile.Construction.Passes.Tdm.StationShear.bridgeTile j mode p b .north k)

def tdmReturnBridge (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    List StringMove :=
  List.ofFn fun k : Fin 7 =>
    (pos (Tile.Construction.Passes.Tdm.StationShear.returnX p) 12 (-4+(k.val : Int)),
      Tile.Construction.Passes.Tdm.StationShear.bridgeTile j mode p b .returning k)

/-- Native station order inserts a bridge before its shifted endpoint;
it is not the order of the union of the stock subfamilies. -/
def tdmStation (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) : List StringMove :=
  let body := (Tile.Construction.Passes.Tdm.North.nativeStation j mode p b).flatMap fun m =>
    let moved := Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j mode p b m
    if m.1 = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
      tdmNorthBridge j mode p b ++ [moved]
    else if m.1 = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
      tdmReturnBridge j mode p b ++ [moved]
    else [moved]
  let guide := (List.finRange 63).map fun i =>
    (Tile.Construction.Passes.Tdm.North.point
        (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i),
      GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel (j,mode,p))
        (Tile.Construction.Passes.Tdm.GuideFamily.baseTile i))
  body ++ guide ++ [(pos 31 1 0,Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mode p)]

/-- The standard negative-shear route's source labels specialized to TDM.
Every branch calls the actual TDM source spelling constructor. -/
def tdmRouteSpell (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.LR → String
  | .resetStart => Tile.Construction.Passes.Tdm.RouteFamily.resetStart j mode p
  | .tailEdge i => Tile.Construction.Passes.Tdm.RouteFamily.tailEdge j mode p i
  | .tailFork => Tile.Construction.Passes.Tdm.RouteFamily.tailFork j mode p
  | .lowerStart first => Tile.Construction.Passes.Tdm.RouteFamily.lowerStart j mode p first
  | .lowerEdge first i => Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge j mode p first i
  | .westIn => Tile.Construction.Passes.Tdm.RouteFamily.westIn j mode p
  | .westEdge i => Tile.Construction.Passes.Tdm.RouteFamily.westEdge j mode p i
  | .westArrive => Tile.Construction.Passes.Tdm.RouteFamily.westArrive j mode p
  | .upperStart => Tile.Construction.Passes.Tdm.RouteFamily.upperStart j mode p
  | .headEdge i => Tile.Construction.Passes.Tdm.RouteFamily.headEdge j mode p i
  | .launch => Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j mode p
  | .shear l k => Tile.Construction.Family.F0Tdm.shearSpelling (tdmRouteSpell j mode p l) k
  | .missing => "<missing-crossing>"

/-- A DELAY generation retains the initial stage word and frame.  Its
current word/control/frame are mathematical source functions of that same
entry; final N therefore cannot manufacture a new word witness. -/
structure DelayRun where
  original : WordVersion
  entryFrame : NativeFrame
  mode : Tile.Construction.Passes.Delay.Control.Mode
  entryParity : Tile.Construction.Passes.Delay.Control.Parity
  generation : Nat

def DelayRun.word (r : DelayRun) : WordVersion :=
  { r.original with version := r.original.version+r.generation
                    bits := Tile.Construction.Passes.Delay.Word.stageRow r.original.bits
                        r.generation }

def DelayRun.initial (r : DelayRun) : Tile.Construction.Passes.Delay.Control.DState :=
  Tile.Construction.Passes.Delay.Word.passStart r.generation

def DelayRun.parity (r : DelayRun) : Tile.Construction.Passes.Delay.Control.Parity :=
  if r.generation % 2 = 0 then r.entryParity else r.entryParity.flip

def DelayRun.frame (r : DelayRun) : NativeFrame :=
  ⟨r.entryFrame.place (pos 0 (17*(r.generation : Int)) 0),r.entryFrame.turn⟩

def DelayRun.finalState (r : DelayRun) : Tile.Construction.Passes.Delay.Control.DState :=
  Engine.finalState (.delay r.initial) r.word.bits

def DelayRun.key (r : DelayRun) : Tile.Construction.Passes.Delay.Control.DKey :=
  Tile.Construction.Passes.Delay.Control.keyOf r.finalState

def DelayRun.next (r : DelayRun) : DelayRun := { r with generation := r.generation+1 }

/-- CP37 section 6.3's native turned receiver frame, using the ORIGINAL
word length and the original DELAY entry frame. -/
def DelayRun.turnedFrame (r : DelayRun) : NativeFrame :=
  let L : Int := r.original.bits.length
  ⟨r.entryFrame.place (pos (32*L+12) (32*L-12) 0),(1 : Fin 4)+r.entryFrame.turn⟩

/-- Concrete outgoing pass parameters.  DELAY's start control is entry
metadata; a legal incoming handoff below fixes that control exactly. -/
inductive RunKind where
  | out (side : Fin 4) (odd : Bool)
  | lift1 (parity : Tile.Construction.Passes.Delay.Control.Parity)
  | copy (parity : Tile.Construction.Passes.Delay.Control.Parity) (pass : Fin 2) (mode : Bool)
  | travel (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (mode : Tile.Construction.Travel.TrvKey.Mode)
  | delay (run : DelayRun)
  | tdm (pass : Fin 3) (mode parity : Bool)
  | tdn (pass : Fin 12) (parity : Bool)

structure RunContext where
  word : WordVersion
  kind : RunKind

/-- A BTERM return inherits the actual final source row and its output prefix
; a live key alone is not its registration. -/
structure OutExit (word : WordVersion) (side : Fin 4) (odd : Bool) where
  column : Fin word.bits.length
  final : column.val+1 = word.bits.length
  trace : OutColumn side odd word.bits column
  live : (cbpData side odd).keyOf trace.row.t = 3

/-- Station/return alternatives are separate constructors.  Their controls
are literal retained-word prefix runs, not independently chosen states. -/
inductive SourcePiece where
  | outStation (word : WordVersion) (side : Fin 4) (odd : Bool)
      (column : Fin word.bits.length) (trace : OutColumn side odd word.bits column)
  | outExtra (word : WordVersion) (side : Fin 4) (odd : Bool)
      (exit : OutExit word side odd)
  | bterm (word : WordVersion) (side : Fin 4) (odd : Bool)
      (exit : OutExit word side odd)
  | lift1 (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
      (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits) = some key)
  | copy (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (pass : Fin 2) (mode : Bool)
  | travelStation (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (mode : Tile.Construction.Travel.TrvKey.Mode) (column : Fin word.bits.length)
  | travelRoute (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
      (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key))
  | delayStation (run : DelayRun) (column : Fin run.word.bits.length)
  | delayIdle (run : DelayRun) (phase : Nat) (key : run.key = .idle phase)
  | delayNew (run : DelayRun)
      (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final)
  | delayTail (run : DelayRun)
      (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final)
      (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true)
  | tdmStation (word : WordVersion) (pass : Fin 3) (mode parity : Bool)
      (column : Fin word.bits.length)
  | tdmRoute (word : WordVersion) (pass : Fin 3) (mode parity : Bool)
  | tdnStation (word : WordVersion) (pass : Fin 12) (parity : Bool)
      (column : Fin word.bits.length)
  | tdnRoute (word : WordVersion) (pass : Fin 12) (parity : Bool)

def SourcePiece.context : SourcePiece → RunContext
  | .outStation word side odd _ _ => ⟨word,.out side odd⟩
  | .outExtra word side odd _ => ⟨word,.out side odd⟩
  | .bterm word side odd _ => ⟨word,.out side odd⟩
  | .lift1 word p _ _ => ⟨word,.lift1 p⟩
  | .copy word p j mode => ⟨word,.copy p j mode⟩
  | .travelStation word p mode _ => ⟨word,.travel p mode⟩
  | .travelRoute word p mode _ _ => ⟨word,.travel p mode⟩
  | .delayStation run _ => ⟨run.word,.delay run⟩
  | .delayIdle run _ _ => ⟨run.word,.delay run⟩
  | .delayNew run _ => ⟨run.word,.delay run⟩
  | .delayTail run _ _ => ⟨run.word,.delay run⟩
  | .tdmStation word j mode p _ => ⟨word,.tdm j mode p⟩
  | .tdmRoute word j mode p => ⟨word,.tdm j mode p⟩
  | .tdnStation word j p _ => ⟨word,.tdn j p⟩
  | .tdnRoute word j p => ⟨word,.tdn j p⟩

def SourcePiece.output : SourcePiece → List Bool
  | .outStation _ _ _ _ trace => trace.writtenPrefix ++ [trace.row.bp]
  | .outExtra _ _ _ exit => exit.trace.writtenPrefix ++ [exit.trace.row.bp]
  | .bterm _ _ _ exit => exit.trace.writtenPrefix ++ [exit.trace.row.bp]
  | .lift1 word _ _ _ => Engine.output .lift1 word.bits
  | .copy word _ j _ => Engine.output (.copy j) word.bits
  | .travelStation word _ mode _ => Engine.output (.travel mode) word.bits
  | .travelRoute word _ mode _ _ => Engine.output (.travel mode) word.bits
  | .delayStation run _ | .delayIdle run _ _
  | .delayNew run _ | .delayTail run _ _ => Engine.output (.delay run.initial) run.word.bits
  | .tdmStation word j _ _ _ => Engine.output (.tdm j) word.bits
  | .tdmRoute word j _ _ => Engine.output (.tdm j) word.bits
  | .tdnStation word j _ _ => Engine.output (.tdn j) word.bits
  | .tdnRoute word j _ => Engine.output (.tdn j) word.bits

def depositParams (run : DelayRun)
    (h : ∃ phase bit first final, run.key = .deposit phase bit first final) :
    Tile.Construction.Passes.Delay.DepositRepairStock.Params :=
  (run.mode,run.parity,⟨run.finalState,h⟩)

def SourcePiece.moves (j : Fin 4) : SourcePiece → List StringMove
  | .outStation word side odd c trace =>
      let D := cbpData side odd
      let offset := cbpStationOrigin side odd word.bits.length c.val
      (D.slots trace.row.b trace.row.bp).map fun slot =>
        (Position.translate offset slot.1,
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)
            (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
              (D.tile slot.2.1 trace.row)))
  | .outExtra word side odd exit =>
      [(Position.translate (columnOrigin word.bits.length (word.bits.length-1)) (pos 31 2 0),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
            ((cbpData side odd).head ((cbpData side odd).keyOf exit.trace.row.t))))]
  | .bterm word side odd _ =>
      (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length-1)).map fun m =>
        (m.1,Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)
          (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd .bterm) m.2))
  | .lift1 word p key _ =>
      (Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key word.bits).map fun m =>
          (m.1,plainTile j m.2)
  | .copy word p pass mode =>
      (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p pass mode word.bits).map fun m =>
          (m.1,plainTile j m.2)
  | .travelStation word p mode c =>
      let s := Engine.stateAt (.travel mode) word.bits c.val
      (shiftMoves (columnOrigin word.bits.length c.val)
        (Tile.Construction.Travel.TrvStation.stationPiece p s (word.bits[c.val]'c.isLt))).map
          fun m => (m.1,plainTile j m.2)
  | .travelRoute word p _ key _ =>
      (Tile.Construction.Travel.J.trvRoute p key (word.bits.length-1)).map fun m =>
          (m.1,plainTile j m.2)
  | .delayStation run c =>
      let s := Engine.stateAt (.delay run.initial) run.word.bits c.val
      (Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity s
          (run.word.bits[c.val]'c.isLt)).map
        fun m => (Position.translate (columnOrigin run.word.bits.length c.val) m.1,delayTile j m.2)
  | .delayIdle run phase _ =>
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece run.mode
          run.parity (.idle phase) 0 0
        run.word.bits.length).map fun m => (m.1,delayTile j m.2)
  | .delayNew run h =>
      let a := depositParams run h
      (List.finRange (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length).map
          fun i =>
        let q := Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a) i
        (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
          (pos q.1 q.2.1 q.2.2),Tile.Construction.Passes.Delay.DepositRepairStock.newTile a j i)
  | .delayTail run _ _ =>
      let xs := Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece run.mode
          run.parity run.key
        0 0 run.word.bits.length
      let oldPrefixLength :=
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints
            (32*(run.word.bits.length : Int)-1) 0 run.key).length
      (xs.drop oldPrefixLength).map fun m => (m.1,delayTile j m.2)
  | .tdmStation word pass mode p c =>
      (shiftMoves (columnOrigin word.bits.length c.val)
        (Tile.Construction.Passes.Out.OutgoingSource.tdmStation pass mode p
          (word.bits[c.val]'c.isLt))).map fun m => (m.1,plainTile j m.2)
  | .tdmRoute word pass mode p =>
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (tdmRouteSpell pass mode p))
        word.bits.length).map fun m => (m.1,plainTile j m.2)
  | .tdnStation word pass p c =>
      (shiftMoves (columnOrigin word.bits.length c.val)
        (Tile.Construction.Passes.Tdn.StructJ.srcStation pass p (word.bits[c.val]'c.isLt))).map
          fun m => (m.1,plainTile j m.2)
  | .tdnRoute word pass p =>
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile
          (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
        word.bits.length).map fun m => (m.1,plainTile j m.2)

/-- The actual outer-frame constraint for CBP images; F images are rendered
using the very same `j` supplied to their position action. -/
def SourcePiece.FrameCompatible (piece : SourcePiece) (frame : NativeFrame) : Prop :=
  match piece.context.kind with
  | .out side _ => frame.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side
  | .delay run => frame = run.frame
  | _ => True

/-- Has the current source prefix reached a real choice slot?  A row used
to present a shared reader tile is only a prospective physical alias
before this cut. -/
def SourcePiece.choiceReached : SourcePiece → Nat → Bool
  | .outStation _ side odd _ trace, i =>
      (((cbpData side odd).slots trace.row.b trace.row.bp).take (i+1)).any
        (fun slot => decide (slot.2.2 = Tile.Construction.Select.Select.Mode.choice))
  | .outExtra _ _ _ _, _ | .bterm _ _ _ _, _ => true
  | _, _ => false

def SourcePiece.producer : SourcePiece → Position 3
  | .outStation word side odd c _ =>
      Position.translate (cbpStationOrigin side odd word.bits.length c.val) (pos (-1) 1 0)
  | .travelStation word _ _ c | .tdmStation word _ _ _ c | .tdnStation word _ _ c =>
      Position.translate (columnOrigin word.bits.length c.val) (pos (-1) 1 0)
  | .delayStation run c =>
      Position.translate (columnOrigin run.word.bits.length c.val) (pos (-1) 1 0)
  | .outExtra word _ _ _ | .travelRoute word _ _ _ _
  | .tdmRoute word _ _ _ | .tdnRoute word _ _ =>
      Position.translate (columnOrigin word.bits.length (word.bits.length-1)) (pos 31 1 0)
  | .delayIdle run _ _ | .delayNew run _ =>
      Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1)) (pos 31 1 0)
  | .bterm word _ _ _ =>
      Position.translate (columnOrigin word.bits.length (word.bits.length-1)) (pos 31 2 0)
  | .delayTail run _ _ =>
      Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1)) (pos 32 8 5)
  | .lift1 _ _ _ _ | .copy _ _ _ _ => pos (-1) 1 0

/-- An occurrence is an indexed *source* atom.  Its physical atom and
declared predecessor are calculated from its retained source data. -/
structure Occurrence where
  /-- Exact initial-site/birth identity, interpreted by `HistoryBinding`. -/
  ref : EntryRef
  /-- The already present source predecessor, not an inverse glue witness. -/
  parent : EntryRef
  source : SourcePiece
  frame : NativeFrame
  frame_eq : source.FrameCompatible frame
  nonemptyWord : source.context.word.bits ≠ []
  index : Fin (source.moves frame.turn).length
  /-- A post-choice record names its actual choice occurrence.  A shared
  pre-choice reader retains no prospective write/target commitment. -/
  choice : Option EntryRef
  choice_eq : choice.isSome = source.choiceReached index.val

def Occurrence.localMove (r : Occurrence) : StringMove :=
  (r.source.moves r.frame.turn)[r.index.val]'r.index.isLt

def Occurrence.position (r : Occurrence) : Position 3 := r.frame.place r.localMove.1

def Occurrence.tile (r : Occurrence) : PhysicalTile 3 String := r.localMove.2

def Occurrence.owner (r : Occurrence) : Position 2 := r.source.context.word.sender

def Occurrence.predecessorLocal (r : Occurrence) : Position 3 :=
  if h : r.index.val = 0 then r.source.producer
  else (r.source.moves r.frame.turn)[r.index.val-1]'(by omega) |>.1

def Occurrence.inputFace (r : Occurrence) : Direction 3 :=
  r.frame.direction (Tile.Construction.Select.Select.routeDirection r.localMove.1
      r.predecessorLocal)

def Occurrence.predecessorPosition (r : Occurrence) : Position 3 :=
  r.frame.place r.predecessorLocal

/-- Exact interpretation of the actual choice reference in one OUT row. -/
def cbpChoiceBinding (word : WordVersion) (side : Fin 4) (odd : Bool)
    (column : Fin word.bits.length) (trace : OutColumn side odd word.bits column)
    (frame : NativeFrame) (upto : Nat) (ref : EntryRef)
    (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∃ (i : Fin ((cbpData side odd).slots trace.row.b trace.row.bp).length),
    i.val ≤ upto ∧
    let slot := ((cbpData side odd).slots trace.row.b trace.row.bp)[i.val]'i.isLt
    slot.2.2 = Tile.Construction.Select.Select.Mode.choice ∧
    HistoryBinding seed event ref
      (frame.place (Position.translate
        (cbpStationOrigin side odd word.bits.length column.val) slot.1))
      (Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
          ((cbpData side odd).tile slot.2.1 trace.row)))

/-- Post-choice source records bind the same actual SA atom even in the
common suffix or keyed return. Actual earlierness belongs to history. -/
def Occurrence.ChoiceBinding (r : Occurrence)
    (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String)) : Prop :=
  match r.source, r.choice with
  | .outStation word side odd column trace, some ref =>
      cbpChoiceBinding word side odd column trace r.frame r.index.val ref seed event
  | .outExtra word side odd exit, some ref
  | .bterm word side odd exit, some ref =>
      cbpChoiceBinding word side odd exit.column exit.trace r.frame
        ((cbpData side odd).slots exit.trace.row.b exit.trace.row.bp).length ref seed event
  | _, none => True
  | _, some _ => False

inductive HandoffTarget where
  | outgoing (context : RunContext) (frame : NativeFrame)
  | q6 (word : WordVersion) (parity : Bool) (frame : NativeFrame)

def travelReceiver (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (frame : NativeFrame) : HandoffTarget :=
  match Tile.Construction.Travel.TrvKey.receiver key with
  | .trv mode => .outgoing ⟨word,.travel p.flip mode⟩ frame
  | .delay mode =>
      let run : DelayRun := ⟨word,frame,Tile.Construction.Travel.TrvRoute.delayMode mode,p.flip,0⟩
      .outgoing ⟨run.word,.delay run⟩ frame
  | .tdm mode => .outgoing ⟨word,.tdm 0 (Tile.Construction.Travel.TrvRoute.tdmMode mode)
                  p.flip.toBool⟩ frame
  | .tdn pass => .outgoing ⟨word,.tdn pass p.flip.toBool⟩ frame

/-- Every handoff is the existing source's literal key, word update and
native frame update.  The option is absent for a stopped source prefix. -/
def SourcePiece.handoff (frame : NativeFrame) : SourcePiece → Option HandoffTarget
  | piece@(.bterm word _ odd _) =>
      some
          (.outgoing
          ⟨word.write piece.output,.lift1 (Tile.Construction.Passes.Delay.Control.Parity.ofBool
          (!odd))⟩
        (frame.shift (pos 0 17 0)))
  | piece@(.lift1 word p key _) =>
      some (.outgoing ⟨word.write piece.output,.copy p.flip 0
        (match key with | .D => false | .T => true)⟩ (frame.shift (pos 0 17 7)))
  | piece@(.copy word p pass mode) =>
      if pass.val = 0 then
        some (.outgoing ⟨word.write piece.output,.copy p.flip 1 mode⟩ (frame.shift (pos 0 17 7)))
      else some (.outgoing ⟨word.write piece.output,.travel p.flip
        (if mode then .T else .D)⟩ (frame.shift (pos 0 17 7)))
  | piece@(.travelRoute word p _ key _) =>
      some (travelReceiver (word.write piece.output) p key (frame.shift (pos 0 17 0)))
  | .delayIdle run _ _ | .delayTail run _ _ =>
      some (.outgoing ⟨run.next.word,.delay run.next⟩ run.next.frame)
  | .delayNew run _ =>
      match run.key with
      | .deposit phase _ _ true =>
          some (.outgoing ⟨run.word.write run.original.bits,
            .travel (Tile.Construction.Passes.Delay.Control.uniformLaunch run.parity phase)
              (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode run.mode)⟩
                  run.turnedFrame)
      | _ => none
  | piece@(.tdmRoute word pass mode p) =>
      let nextFrame := frame.shift (pos 0 17 (-7))
      let nextWord := word.write piece.output
      if h : pass.val < 2 then
        some (.outgoing ⟨nextWord,.tdm ⟨pass.val+1,by omega⟩ mode (!p)⟩ nextFrame)
      else
        let run : DelayRun := ⟨nextWord,nextFrame,Tile.Construction.Passes.Tdm.RouteFamily.delayMode
            mode,
          Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p),0⟩
        some (.outgoing ⟨run.word,.delay run⟩ nextFrame)
  | piece@(.tdnRoute word pass p) =>
      let nextFrame := frame.shift (pos 0 17 (-7))
      let nextWord := word.write piece.output
      if h : pass.val < 11 then
        some (.outgoing ⟨nextWord,.tdn ⟨pass.val+1,by omega⟩ (!p)⟩ nextFrame)
      else some (.q6 nextWord (!p) nextFrame)
  | _ => none

/-- All joins outside a serial source subpath are explicit: the station
fork's next-column or reset branch, the BF extra, and N's tail rejoin.
The read/control of each target station is computed in its constructor. -/
inductive PieceJoin : SourcePiece → SourcePiece → Prop
  | outNext (word : WordVersion) (side : Fin 4) (odd : Bool)
      (c d : Fin word.bits.length)
      (before : OutColumn side odd word.bits c) (after : OutColumn side odd word.bits d)
      (column : d.val = c.val+1)
      (control : after.state = before.row.t)
      (written : after.writtenPrefix = before.writtenPrefix ++ [before.row.bp]) :
      PieceJoin (.outStation word side odd c before) (.outStation word side odd d after)
  | outReset (word : WordVersion) (side : Fin 4) (odd : Bool)
      (exit : OutExit word side odd) :
      PieceJoin (.outStation word side odd exit.column exit.trace) (.outExtra word side odd exit)
  | outBody (word : WordVersion) (side : Fin 4) (odd : Bool) (exit : OutExit word side odd) :
      PieceJoin (.outExtra word side odd exit) (.bterm word side odd exit)
  | travelNext (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
      (mode : Tile.Construction.Travel.TrvKey.Mode) (c d : Fin word.bits.length)
          (column : d.val = c.val+1) :
      PieceJoin (.travelStation word p mode c) (.travelStation word p mode d)
  | travelReset (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
      (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin word.bits.length)
          (column : c.val+1 = word.bits.length)
      (key : Tile.Construction.Travel.TrvKey.Key) (live :
          Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key)) :
      PieceJoin (.travelStation word p mode c) (.travelRoute word p mode key live)
  | delayNext (run : DelayRun) (c d : Fin run.word.bits.length) (column : d.val = c.val+1) :
      PieceJoin (.delayStation run c) (.delayStation run d)
  | delayIdle (run : DelayRun) (c : Fin run.word.bits.length)
      (column : c.val+1 = run.word.bits.length) (phase : Nat) (key : run.key = .idle phase) :
      PieceJoin (.delayStation run c) (.delayIdle run phase key)
  | delayNew (run : DelayRun) (c : Fin run.word.bits.length)
      (column : c.val+1 = run.word.bits.length)
      (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final) :
      PieceJoin (.delayStation run c) (.delayNew run deposit)
  | delayRejoin (run : DelayRun)
      (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final)
      (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true) :
      PieceJoin (.delayNew run deposit) (.delayTail run deposit continuing)
  | tdmNext (word : WordVersion) (pass : Fin 3) (mode p : Bool)
      (c d : Fin word.bits.length) (column : d.val = c.val+1) :
      PieceJoin (.tdmStation word pass mode p c) (.tdmStation word pass mode p d)
  | tdmReset (word : WordVersion) (pass : Fin 3) (mode p : Bool)
      (c : Fin word.bits.length) (column : c.val+1 = word.bits.length) :
      PieceJoin (.tdmStation word pass mode p c) (.tdmRoute word pass mode p)
  | tdnNext (word : WordVersion) (pass : Fin 12) (p : Bool)
      (c d : Fin word.bits.length) (column : d.val = c.val+1) :
      PieceJoin (.tdnStation word pass p c) (.tdnStation word pass p d)
  | tdnReset (word : WordVersion) (pass : Fin 12) (p : Bool)
      (c : Fin word.bits.length) (column : c.val+1 = word.bits.length) :
      PieceJoin (.tdnStation word pass p c) (.tdnRoute word pass p)

def ChoiceStep (parent child : Occurrence) : Prop :=
  match parent.choice with
  | some ref => child.choice = some ref
  | none => child.choice = none ∨ child.choice = some child.ref

/-- Before choice, a physical presentation may refine to another real row
only if its entire already committed source prefix is unchanged.  This
does not mutate any earlier occurrence or promise an unplaced output. -/
def PendingRefinement (parent child : Occurrence) : Prop :=
  match parent.source,child.source with
  | .outStation w d p c before,.outStation w' d' p' c' after =>
      w = w' ∧ d = d' ∧ p = p' ∧ c.val = c'.val ∧
      before.state = after.state ∧ before.writtenPrefix = after.writtenPrefix ∧
      parent.choice = none ∧
      (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
        (child.source.moves child.frame.turn).take (parent.index.val+1)
  | _,_ => False

/-- Entering a new OUT column starts pending again; reset/body joins keep
the selected choice reference of their actual final station. -/
def JoinChoice (parent child : Occurrence) : Prop :=
  match parent.source,child.source with
  | .outStation ..,.outStation .. => child.choice = none
  | _,_ => child.choice = parent.choice

/-- The exact source graph.  A local successor uses its declared incoming
face from the chosen source subpath. Nonserial joins are `PieceJoin`, and
handoffs use the literal source-generated target. -/
inductive SourceGraph : Occurrence → Occurrence → Prop
  | serial (parent child : Occurrence)
      (source : parent.source = child.source) (frame : parent.frame = child.frame)
      (index : child.index.val = parent.index.val+1) (choice : ChoiceStep parent child) :
      SourceGraph parent child
  | pending (parent child : Occurrence) (frame : parent.frame = child.frame)
      (index : child.index.val = parent.index.val+1)
      (refine : PendingRefinement parent child) (choice : ChoiceStep parent child) :
      SourceGraph parent child
  | join (parent child : Occurrence) (join : PieceJoin parent.source child.source)
      (frame : parent.frame = child.frame)
      (last : parent.index.val+1 = (parent.source.moves parent.frame.turn).length)
      (first : child.index.val = 0)
      (choice : JoinChoice parent child) :
      SourceGraph parent child
  | handoff (parent child : Occurrence)
      (target : parent.source.handoff parent.frame = some
          (.outgoing child.source.context child.frame))
      (last : parent.index.val+1 = (parent.source.moves parent.frame.turn).length)
      (first : child.index.val = 0) (choice : child.choice = none) :
      SourceGraph parent child

/-- CP31's static source edge checks the declared parent position, full
physical port equality, concrete source graph and exact occurrence ref.
Actual birth lifting and earlier material writers remain theorem goals. -/
structure SourceSuccessor (parent child : Occurrence) : Prop where
  graph : SourceGraph parent child
  parent_eq : child.parent = parent.ref
  position : parent.position = child.predecessorPosition
  adjacent : nbr child.position child.inputFace = parent.position
  port : ∃ g : String, child.tile child.inputFace = some g ∧
    parent.tile child.inputFace.opposite = some g

/-- All non-handoff joins preserve this exact rooted word and source run. -/
theorem PieceJoin.context_eq {a b : SourcePiece} (h : PieceJoin a b) :
    a.context = b.context := by
  cases h <;> rfl

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- The observed bay gate starts the actual OUT source. Its anchor is the
actual earlier bay fork, not a free bay identifier. The receiver is the
real BF launcher tile; only its contact face agrees with the gate output. -/
def OutgoingJoin (parent : Occurrence)
    (child : Tile.Construction.Passes.Out.OutgoingSource.Occurrence) : Prop :=
  match parent.source,child.source with
  | .fanGate root _ bay,.outStation word side odd column _ =>
      word = root.bayWord bay parent.parent ∧ side = root.side ∧ odd = !root.fanParity ∧
      column.val = 0 ∧ child.index.val = 0 ∧ child.frame = root.bayFrame bay ∧
      child.choice = none ∧
      child.tile = fanTile root.side (Tile.Construction.Passes.Fan.Core.bfLauncherTile
          (!root.fanParity))
  | _,_ => False

structure OutgoingSuccessor (parent : Occurrence)
    (child : Tile.Construction.Passes.Out.OutgoingSource.Occurrence) : Prop where
  graph : OutgoingJoin parent child
  parent_eq : child.parent = parent.ref
  position : parent.position = child.predecessorPosition
  adjacent : nbr child.position child.inputFace = parent.position
  port : ∃ g : String, child.tile child.inputFace = some g ∧
    parent.tile child.inputFace.opposite = some g

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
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

/-- A nonblank complete physical function, checked on the exact six-face ABI. -/
def nonblank (tile : PhysicalTile 3 String) : Bool :=
  (List.finRange 6).any fun face => (tile (Tile.Construction.Family.Seed.direction face)).isSome

/-- The fixed finite domain is precisely the active physical part of U*.
The certificate never selects a smaller source-control or reachable subset. -/
@[irreducible] noncomputable def nonblankStock : Finset (PhysicalTile 3 String) :=
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock.filter fun tile =>
      nonblank tile = true

abbrev Tile := {tile : PhysicalTile 3 String // tile ∈ nonblankStock}

noncomputable instance tileFintype : Fintype Tile := inferInstance

/-- Finite orientation projection of CP30's tagged paper role carrier R.
For each physical t, take P(t) = {pred(r) | tileOf(r)=t}. Every membership
p in P(t) retains a witness r in the original carrier. Its all-role contact
and initial-occupancy clauses therefore descend to (t,p), and its original
HEAD witness supplies the projected HEAD role. The child witness is projected
into the same carrier. Erasing only identical (t,p) pairs loses none of these
quantifiers; different predecessor directions remain distinct roles.

This is a proof sketch of how the retained paper witness would supply this
orientation component, not a Lean existence proof. The data below are not the
exact installed source-constructor corpus or the C0--C13 source/effect
certificate. Those separate contracts do not use a sourceIncoming = auditPi
identity. -/
structure Certificate where
  predecessors : Tile → Finset (Direction 3)

abbrev Role (certificate : Certificate) :=
  Sigma fun tile : Tile => {direction : Direction 3 // direction ∈ certificate.predecessors tile}

noncomputable instance roleFintype (certificate : Certificate) : Fintype (Role certificate) :=
  inferInstance

def tileOf {certificate : Certificate} (role : Role certificate) : PhysicalTile 3 String :=
  role.1.val

def pred {certificate : Certificate} (role : Role certificate) : Direction 3 := role.2.val

/-- The predecessor relation is exactly the WHOLE matching fibre of U* on
the role's designated face; it is not certificate-supplied extra data. -/
def Prev {certificate : Certificate} (role : Role certificate)
    (tile : PhysicalTile 3 String) : Prop :=
  tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
    ∃ label : String, tileOf role (pred role) = some label ∧
      tile (pred role).opposite = some label

/-- Ordinary Q6 HEAD LU for either parity, under the installed frame map.
`Tile.Construction.Prefix.Decrement.reader_eq_raw` pins both to their actual restored LU source. -/
def ordinaryHead (parity : Bool) (turn : Fin 4) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn (Tile.Construction.Prefix.Spelling.physicalSpell
      (Tile.Construction.Prefix.Decrement.reader parity false))

/-- The actual singleton initializer's centre, kept separate from any
runtime source-parent interpretation of its support-mask incidences. -/
def initialRoot (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1) : Position 3 :=
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  Tile.Construction.Seed.MacroSeedDecode.placeR5 code.tiles.length input.origin
      Tile.Construction.Seed.MacroSeedProgram.centreRel

/-- Occupancy alone is the paper initial base. No exact matching and no
absence of native RET fixture aliases is asserted. -/
def InitiallyOccupied (certificate : Certificate) (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1)
    (position : Position 3) (role : Role certificate) : Prop :=
  ∃ tile, (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
    (nbr position (pred role)) = some tile

/-- The exact static certificate proposition. Coverage is on EVERY fixed
nonblank U* tile; contacts quantify EVERY retained predecessor role. All
actual construction/history and dynamic source-authentication claims remain
outside this finite certificate. -/
structure Valid (certificate : Certificate) : Prop where
  coverage : ∀ tile : Tile, (certificate.predecessors tile).Nonempty
  nonblank_pred : ∀ role : Role certificate,
    ∃ label : String, tileOf role (pred role) = some label
  contact : ∀ (role : Role certificate) (tile : PhysicalTile 3 String)
    (direction : Direction 3),
    tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileOf role) tile
        direction →
      (direction = pred role ∧ Prev role tile) ∨
        ∃ child : Role certificate, tile = tileOf child ∧ direction.opposite = pred child
  head : ∀ (parity : Bool) (turn : Fin 4),
    ∃ role : Role certificate, tileOf role = ordinaryHead parity turn ∧ pred role = zm
  root_base : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (_htemp : code.temperature = 1) (hseed : code.seed.length = 1)
    (position : Position 3) (role : Role certificate),
    position = initialRoot code hseed →
    (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed position =
        some (tileOf role) →
    InitiallyOccupied certificate code hcode hseed position role
  other_base : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (_htemp : code.temperature = 1) (hseed : code.seed.length = 1)
    (position : Position 3) (role : Role certificate),
    position ≠ initialRoot code hseed →
    (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed position =
        some (tileOf role) →
    InitiallyOccupied certificate code hcode hseed position role

/-- Existence of the finite paper certificate is an OPEN proposition,
not a caller-supplied model, physical stock, or source-validity predicate. -/
def ExistsCertificate : Prop := ∃ certificate : Certificate, Valid certificate

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic


