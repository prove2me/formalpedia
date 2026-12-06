-- Prove2me | Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0
-- name    : Tile_Construction_Passes_Cbp_Adm0
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:02:49.82539+00:00
-- url     : https://prove2.me/theorems/f0acc43b-fa97-592f-bc65-f7c321f46e41
-- title:
--   Tile.Construction.Passes.Cbp.Adm0
-- statement:
--   Actual finite material cuts and the fixed lineage/Adm0 family of M3 §1. -/.
--
--   Definition layer of module `Tile.Construction.Passes.Cbp.Adm0` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Platform_Construction_seed_represented`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/Adm0.lean

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
import Theorems.hex_70.hex_55.Thm_Tile_Construction_Platform_Construction_seed_represented
import Definitions.hex_ba.hex_d0.Def_Tile_Construction_Passes_Declared
import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Adm0

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Prefix.Source

universe u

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

namespace SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

/-- Only entered phases have material obligations. RACE's APEX and claim
use their actual positive-parent chain; they assert no future winning arm. -/
inductive ReceiverPhase {code : CanonicalTargetCode 2} (context : ReceiverContext code) where
  | q6 | chain
  | probe (row : Fin (context.height+1))
  | reset (row : Fin context.height)
  | ret | cd

/-- A SELECT stage retains its input version and native frame without
retaining a prospective future row or option before its actual choice. -/
structure SelectStage where
  word : WordVersion
  side : Fin 4
  odd : Bool
  frame : NativeFrame
  frame_eq : frame.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side

inductive DispatchPhase (root : Dispatch.Root) where
  | cbp (phase : Fin (root.content.n+1))
  | fup (pass : Fin 9)
  | fan

inductive Stage (code : CanonicalTargetCode 2) where
  | receiver (context : ReceiverContext code) (phase : ReceiverPhase context)
  | select (data : SelectStage)
  | dispatch (root : Dispatch.Root) (phase : DispatchPhase root)
  | outgoing (context : RunContext) (frame : NativeFrame)

/-- Source guard tags distinguish the five pass-entry atoms from an
explicit occupied cell in a native receiver cut. -/
inductive Kind where
  | read (column : Nat) (bit : Bool)
  | exit (column : Nat) (final : Bool)
  | cap | stop | parent | cut

structure Need where
  kind : Kind
  position : Position 3

/-- The ordinary next-pass strip is the source's literal read/exit/cap,
left-stop and entry-parent list. Its word may have a false header in DELAY;
it is not replaced by an initialized copy of the original word. -/
def strip (word : WordVersion) (frame : NativeFrame) : List Need :=
  (List.finRange word.bits.length).flatMap (fun column =>
    [⟨.read column.val (word.bits.get column),
      frame.place (Position.translate (columnOrigin word.bits.length column.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (word.bits.get column)))⟩,
     ⟨.exit column.val (decide (column.val+1 = word.bits.length)),
      frame.place (Position.translate (columnOrigin word.bits.length column.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
            (column.val+1 = word.bits.length))))⟩]) ++
  [⟨.cap,frame.place (Position.translate (columnOrigin word.bits.length (word.bits.length-1))
      (Tile.Checker.TreeStock.pos 31 1 1))⟩,
   ⟨.stop,frame.place (Tile.Checker.TreeStock.pos (-1) 8 4)⟩,
   ⟨.parent,frame.place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩]

/-- The actual continuing reset needs its fork, every current-row guide,
and the inherited head stop. The latter can be the PRECEDING reset head
mark: `Tile.Construction.Probe.RowProducers.next_reset_headGuard_eq_mark/mem`, rather than a
writer in the current PROBE row. -/
def resetSites {code : CanonicalTargetCode 2} (context : ReceiverContext code)
    (row : Fin context.height) : List (Position 3) :=
  let n := (Tile.Construction.Probe.RowFrame.probeTail context.fields.ds row.val).length
  let offset := Tile.Construction.Probe.RowFrame.rowOffset context.C context.M context.fields.ds
      row.val
  ((Tile.Checker.TreeStock.pos 31 1 0) ::
    ((List.range (n+1)).map (fun column => Position.translate
      (Tile.Checker.TreeStock.pos (-32*(column : Int)) 0 0)
      (Tile.Checker.TreeStock.pos 31 8 6))) ++
    [Position.translate (Tile.Checker.TreeStock.pos (-32*(n : Int)) 0 0)
      (Tile.Checker.TreeStock.pos (-1) 8 4)]).map
        (fun point => context.place (Position.translate offset point))

/-- Every receiver need is an exact source occupied cut. No vacancy,
reserve, completion, or generic occupied-site predicate is part of this data. -/
@[irreducible] def receiverNeeds {code : CanonicalTargetCode 2} (hcode : code.Valid)
    (hseed : code.seed.length = 1) (context : ReceiverContext code) :
    ReceiverPhase context → List Need
  | .q6 => ((Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc context.C context.M
      context.fields).toList.map
      (fun point => ⟨.cut,context.place point⟩))
  | .chain => ((Tile.Construction.Chain.Chain.blockerSet context.C context.M).toList.map
      (fun point => ⟨.cut,context.place point⟩))
  | .probe row =>
      (((Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS context.side context.C context.M
          context.fields.ds row.val).cutOccupied Tile.Construction.Prefix.ProbeState.State.head true
          (Tile.Construction.Probe.RowFrame.probeTail context.fields.ds row.val)).toList.map
        (fun point => ⟨.cut,context.place point⟩))
  | .reset row => (resetSites context row).map (fun point => ⟨.cut,point⟩)
  | .ret => (Tile.Construction.Return.WinnerReturnForced.blockers context.retWidth
              context.height).map
      (fun cell => ⟨.cut,(context.retFrame hcode hseed).ρ
          (Tile.Checker.TreeStock.pos cell.1 cell.2.1 cell.2.2)⟩)
  | .cd => (Tile.Construction.Return.CdNativeJ.blockersL context.cdWidth).map
      (fun point => ⟨.cut,context.cdPlace hcode hseed (Tile.Construction.Passes.Out.BtermLiftJ.P
          point)⟩)

@[irreducible] def needs {code : CanonicalTargetCode 2} (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Stage code → List Need
  | .receiver context phase => receiverNeeds hcode hseed context phase
  | .select data => strip data.word data.frame
  | .dispatch root (.cbp phase) => strip (root.phaseWord phase.val) (root.phaseFrame phase.val)
  | .dispatch root (.fup pass) => strip (root.fupWord pass) (root.fupFrame pass)
  | .dispatch root .fan => strip root.fanWord root.fanFrame
  | .outgoing context frame => strip context.word frame

/-- The stage tag does not commit an unchosen CBP row. Whole native
contexts and all actual pass/generation parameters are retained. -/
def stage {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} :
    AuthSource code hcode hseed → Option (Stage code)
  | .receiver context (.q6 ..) => some (.receiver context .q6)
  | .receiver context (.chain _) => some (.receiver context .chain)
  | .receiver context (.probe row _) => some (.receiver context (.probe row))
  | .receiver context (.reset row _) => some (.receiver context (.reset row))
  | .receiver context (.ret _) => some (.receiver context .ret)
  | .receiver context (.cd _) => some (.receiver context .cd)
  | .receiver _ (.apex _) | .receiver _ .claim => none
  | .selectStation role _ => some (.select ⟨role.word,role.side,role.odd,role.frame,role.frame_eq⟩)
  | .selectReturn role _ => some (.select ⟨role.word,role.side,role.odd,role.frame,role.frame_eq⟩)
  | .dispatch role => match role.source with
      | .cbpStation root phase _ _ | .cbpExtra root phase _ _ | .cbpReturn root phase _ _ =>
          some (.dispatch root (.cbp phase))
      | .fupStation root pass _ | .fupPrefix root pass | .fupSegment root pass _ | .fupHead root pass =>
          some (.dispatch root (.fup pass))
      | .fanStation root _ | .fanReset root _ | .fanHead root _ | .fanGate root _ _ =>
          some (.dispatch root .fan)
  | .outgoing role => some (.outgoing role.source.context role.frame)

/-- The conditional receiver writer fibre is a CLOSED list of earlier
source families/rows in the same anchored context. In particular current
probe guides and prior reset/CHAIN stops are distinct cases. -/
def receiverWriter {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {context : ReceiverContext code} :
    ReceiverPhase context → ReceiverRole hcode hseed context → Prop
  | .chain,.q6 .. => True
  | .probe row,.q6 .. | .probe row,.chain _ => row.val = 0
  | .probe row,.probe previous _ => previous.val+1 = row.val
  | .probe row,.reset previous _ => previous.val+1 = row.val
  | .reset row,.probe current _ => current.val = row.val
  | .reset row,.reset previous _ => previous.val+1 = row.val
  | .reset row,.q6 .. | .reset row,.chain _ => row.val = 0
  | .ret,.claim | .ret,.q6 .. | .ret,.chain _ | .ret,.probe .. | .ret,.reset .. => True
  | .cd,.ret _ | .cd,.chain _ => True
  | _,_ => False

/-- The actual CHAIN piece script, identical to `walkMovesS` before
its source cells are evaluated. Source component occurrences are retained
through this list, rather than recovered from an equal physical tile. -/
def receiverChainPieces {code : CanonicalTargetCode 2} (context : ReceiverContext code) :
    List (Tile.Construction.Prefix.Q6serGen.CKind × Int) :=
  (.P,(context.C : Int)+2) :: (.F,(context.C : Int)+1) ::
    (Tile.Construction.Chain.Chain.mtail context.C ++
      (Tile.Construction.Chain.Chain.qtail 2 context.C ++
          Tile.Construction.Chain.Chain.wtail context.C context.M))

/-- A particular source component and ordinal of the actual flattened
CHAIN. Both the global occurrence index and its complete framed move are
fixed; matching an arbitrary CHAIN tile at the same site is insufficient. -/
def chainPieceWriter {code : CanonicalTargetCode 2} (context : ReceiverContext code)
    (kind : Tile.Construction.Prefix.Q6serGen.CKind) (column : Int) (ordinal : Nat)
    (index : Fin context.chainMoves.length) : Prop :=
  ∃ before after : List (Tile.Construction.Prefix.Q6serGen.CKind × Int),
    receiverChainPieces context = before ++ (kind,column) :: after ∧
    index.val = (Tile.Construction.Prefix.ProbeTailDrivers.routeS context.side before).length +
        ordinal ∧
    ∃ move : StringMove,
      (Tile.Construction.Prefix.ProbeTailDrivers.pmS context.side (kind,column))[ordinal]? =
          some move ∧
      context.chainMoves.get index = (context.place move.1,move.2)

/-- The complete odd native store returnPort of the actual Q6 transition.
Its north shift, tail patch, spelling, source-column origin and lane frame
are the same constructors used by `ReceiverContext.q6Moves`. -/
def selectStoreMove {code : CanonicalTargetCode 2} (context : ReceiverContext code)
    (column : Fin context.original.bits.length) : StringMove :=
  let state := q6StateBefore context.original.bits column.val
  let bit := context.original.bits.get column
  let move := Tile.Construction.Prefix.StoreRoute.terminalCell state bit .returnPort
  let offset := stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
      context.original.bits.length column.val
  (context.place (Position.translate offset move.1),
    Tile.Construction.Frames.Frozen.tile context.turn
        (Tile.Construction.Prefix.Spelling.physicalSpell move.2))

/-- Every demanded SELECT guard has its literal earlier source writer:
Q6 normalized store for a read, M27 for a nonfinal exit, F25 for both the
final exit and cap, HE33 for the stop, and the actual last CD/BGATE move
for the entry parent. CP4 `an earlier draft-PREENTRY-INTERFACE-JOIN` §3; receiver
envelope §6; `r5-paper-proof.md:1071`. Earlier birth is still supplied by
`Realized`, and `Recipe.selectReceiver.site` remains a separate equality. -/
def selectReceiverWriter {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {context : ReceiverContext code} :
    Need → ReceiverRole hcode hseed context → Prop
  | ⟨.read column bit,_⟩,.q6 sourceColumn index =>
      sourceColumn.val = column ∧
      bit = (Tile.Construction.Prefix.Transition.step
        (q6StateBefore context.original.bits sourceColumn.val)
        (context.original.bits.get sourceColumn)).1 ∧
      (context.q6Moves sourceColumn).get index = selectStoreMove context sourceColumn
  | ⟨.exit column false,_⟩,.chain index =>
      column+1 < context.workingWord.length ∧ chainPieceWriter context .M column 27 index
  | ⟨.exit column true,_⟩,.chain index =>
      column+1 = context.workingWord.length ∧ column = context.C+1 ∧
      chainPieceWriter context .F ((context.C : Int)+1) 25 index
  | ⟨.cap,_⟩,.chain index => chainPieceWriter context .F ((context.C : Int)+1) 25 index
  | ⟨.stop,_⟩,.chain index => chainPieceWriter context .HE 1 33 index
  | ⟨.parent,_⟩,.cd index => index.val+1 = (context.cdMoves hcode hseed).length
  | _,_ => False

/-- A seed/TDN receipt supplies the complete initial Q6 strip. CHAIN
retains just its inherited `drpStop` from that original receipt. -/
def IncomingNeed {code : CanonicalTargetCode 2} (context : ReceiverContext code)
    (phase : ReceiverPhase context) (need : Need) : Prop :=
  match phase with
  | .q6 => True
  | .chain => need.position = context.place Tile.Construction.Prefix.ReaderChainMaterial.drpStop
  | _ => False

def SelectorWriter {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} (final : SelectReturnRole) : AuthSource code hcode hseed → Prop
  | .selectStation role _ => role.word = final.word ∧ role.side = final.side ∧
      role.odd = final.odd ∧ role.frame = final.frame
  | .selectReturn role _ => role.word = final.word ∧ role.side = final.side ∧
      role.odd = final.odd ∧ role.frame = final.frame
  | _ => False

/-- Only the preceding actual completed pass can write the next dispatch
strip. The nine FUP passes and the FUP.9→FAN seam remain distinct cases. -/
def DispatchPrecedes (root : Dispatch.Root) : DispatchPhase root → Dispatch.SourcePiece → Prop
  | .cbp current,.cbpStation old previous _ _
  | .cbp current,.cbpExtra old previous _ _
  | .cbp current,.cbpReturn old previous _ _ => old = root ∧ previous.val+1 = current.val
  | .fup current,.cbpStation old previous _ _
  | .fup current,.cbpExtra old previous _ _
  | .fup current,.cbpReturn old previous _ _ =>
      old = root ∧ current.val = 0 ∧ previous.val = root.content.n
  | .fup current,.fupStation old previous _
  | .fup current,.fupPrefix old previous
  | .fup current,.fupSegment old previous _
  | .fup current,.fupHead old previous => old = root ∧ previous.val+1 = current.val
  | .fan,.fupStation old previous _ | .fan,.fupPrefix old previous
  | .fan,.fupSegment old previous _ | .fan,.fupHead old previous => old = root ∧ previous.val = 8
  | _,_ => False

def FanWriter (root : Dispatch.Root) : Dispatch.SourcePiece → Prop
  | .fanStation old _ | .fanReset old _ | .fanHead old _ | .fanGate old _ _ => old = root
  | _ => False

/-- The final turned DELAY strip may have writers in distinct generations.
Every permitted writer is an actual indexed DELAY station, idle reset,
repaired N or continuing tail of the SAME original word/entry frame.
This includes unchanged cap/head/continuing roles; it does not assert that
all five final guards are `newTile`, nor equate stage output to the original. -/
def DelayWriter (final : DelayRun) : SourcePiece → Prop
  | .delayStation old _ | .delayIdle old _ _ | .delayNew old _ | .delayTail old _ _ =>
      old.original = final.original ∧ old.entryFrame = final.entryFrame ∧
      old.mode = final.mode ∧ old.entryParity = final.entryParity ∧
      old.generation ≤ final.generation
  | _ => False

/-- A closed source-writer recipe, not an arbitrary writer predicate.
Each noninitial case selects a genuine indexed source list and its whole
six-face function at the demanded site. Auxiliary exits/heads are actual
past dependencies when interpreted by `Realized` below. -/
inductive Recipe (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Stage code → Need → Type
  | receiver (context : ReceiverContext code) (phase : ReceiverPhase context)
      (need : Need) (writer : ReceiverRole hcode hseed context)
      (allowed : receiverWriter phase writer) (site : writer.move.1 = need.position) :
      Recipe code hcode hseed (.receiver context phase) need
  | selectReceiver (context : ReceiverContext code) (data : SelectStage) (need : Need)
      (writer : ReceiverRole hcode hseed context) (allowed : selectReceiverWriter need writer)
      (word : data.word = context.selectWord) (side : data.side = context.selectSide)
      (parity : data.odd = false) (frame : data.frame = context.selectFrame hcode hseed)
      (site : writer.move.1 = need.position) : Recipe code hcode hseed (.select data) need
  | incoming (context : ReceiverContext code) (phase : ReceiverPhase context) (need : Need)
      (allowed : IncomingNeed context phase need) (gate writer : Occurrence)
      (target : gate.source.handoff gate.frame = some (.q6 context.original true
          context.firstFrame))
      (last : gate.index.val+1 = (gate.source.moves gate.frame.turn).length)
      (gateRef : context.gate = gate.ref) (sameSource : writer.source.context = gate.source.context)
      (frame : writer.frame = gate.frame) (site : writer.position = need.position) :
      Recipe code hcode hseed (.receiver context phase) need
  | seed (context : ReceiverContext code) (phase : ReceiverPhase context) (need : Need)
      (allowed : IncomingNeed context phase need) (anchor : SeedQ6Anchor code hcode hseed)
      (word : context.original = seedQ6Word code hcode hseed anchor.branch)
      (receiver : context.receiver = seedQ6Receiver code hseed anchor.branch)
      (side : context.side = Tile.Construction.Model.ServiceInstallLayout.opp
          (Tile.Construction.Seed.MacroSeedLane.sideIdx anchor.branch))
      (frame : context.firstFrame = seedQ6FirstFrame code hseed anchor.branch)
      (gate : context.gate = .seed (seedQ6GatePosition code hseed anchor.branch))
      (tile : TileType 3 (GluePort String))
      (present : FullAtomAt (simulator code hcode hseed).seed need.position tile) :
      Recipe code hcode hseed (.receiver context phase) need
  | dispatchPrevious (root : Dispatch.Root) (phase : DispatchPhase root) (need : Need)
      (writer : Dispatch.Occurrence) (previous : DispatchPrecedes root phase writer.source)
      (site : writer.position = need.position) :
      Recipe code hcode hseed (.dispatch root phase) need
  | selectPhaseZero (root : Dispatch.Root) (phase : Fin (root.content.n+1)) (need : Need)
      (zero : phase.val = 0) (final : SelectReturnRole) (choice : EntryRef)
      (writer : AuthSource code hcode hseed) (allowed : SelectorWriter final writer)
      (word : root.word.bits = final.exit.output) (owner : final.word.sender = root.word.sender)
      (side : final.side = root.side) (parity : final.odd = root.parity)
      (frame : final.frame = root.frame) (body : final.extra = false)
      (last : final.index.val+1 = final.moves.length) (site : writer.move.1 = need.position) :
      Recipe code hcode hseed (.dispatch root (.cbp phase)) need
  | fanOutgoing (context : RunContext) (frame : NativeFrame) (need : Need)
      (gate writer : Dispatch.Occurrence) (root : Dispatch.Root)
      (live : root.fanFinalState = .done) (bay : Fin 3)
      (source : gate.source = .fanGate root live bay)
      (word : context.word = root.bayWord bay gate.parent)
      (kind : context.kind = .out root.side (!root.fanParity))
          (nativeFrame : frame = root.bayFrame bay)
      (allowed : FanWriter root writer.source) (site : writer.position = need.position) :
      Recipe code hcode hseed (.outgoing context frame) need
  | outgoing (context : RunContext) (frame : NativeFrame) (need : Need)
      (gate writer : Occurrence)
      (target : gate.source.handoff gate.frame = some (.outgoing context frame))
      (last : gate.index.val+1 = (gate.source.moves gate.frame.turn).length)
      (sameSource : writer.source.context = gate.source.context)
          (sameFrame : writer.frame = gate.frame)
      (site : writer.position = need.position) : Recipe code hcode hseed (.outgoing context frame)
          need
  | delayFinal (context : RunContext) (frame : NativeFrame) (need : Need)
      (gate writer : Occurrence) (run : DelayRun)
      (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final)
      (source : gate.source = .delayNew run deposit)
      (target : gate.source.handoff gate.frame = some (.outgoing context frame))
      (last : gate.index.val+1 = (gate.source.moves gate.frame.turn).length)
      (allowed : DelayWriter run writer.source)
      (writerFrame : ∃ old : DelayRun, writer.source.context.kind = .delay old ∧ writer.frame =
          old.frame)
      (site : writer.position = need.position) : Recipe code hcode hseed (.outgoing context frame)
          need

/-- The writer is the exact constructor selected by the recipe. A native
seed atom is represented separately and has its literal full seed lookup. -/
def Recipe.writer {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {target : Stage code} {need : Need} :
    Recipe code hcode hseed target need → Option (AuthSource code hcode hseed)
  | .receiver context _ _ writer _ _ => some (.receiver context writer)
  | .selectReceiver context _ _ writer .. => some (.receiver context writer)
  | .incoming _ _ _ _ _ writer .. => some (.outgoing writer)
  | .seed .. => none
  | .dispatchPrevious _ _ _ writer .. => some (.dispatch writer)
  | .selectPhaseZero _ _ _ _ _ _ writer .. => some writer
  | .fanOutgoing _ _ _ _ writer .. => some (.dispatch writer)
  | .outgoing _ _ _ _ writer .. | .delayFinal _ _ _ _ writer .. => some (.outgoing writer)

def Recipe.auxiliary {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {target : Stage code} {need : Need} :
    Recipe code hcode hseed target need → List (AuthSource code hcode hseed)
  | .incoming _ _ _ _ gate .. => [.outgoing gate]
  | .selectPhaseZero _ _ _ _ final choice .. => [.selectReturn final choice]
  | .fanOutgoing _ _ _ gate .. => [.dispatch gate]
  | .outgoing _ _ _ gate .. | .delayFinal _ _ _ gate .. => [.outgoing gate]
  | _ => []

/-- An actual consuming phase entry is distinct from its immutable word
provenance anchor. Final DELAY deposit/cap/wall/roof witnesses precede the
NEXT turned TRAVEL LU, not the original DELAY entry or every N prefix. -/
def IsEntry {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} :
    AuthSource code hcode hseed → Prop
  | .receiver _ (.q6 column index) => column.val = 0 ∧ index.val = 0
  | .receiver _ (.chain index) | .receiver _ (.probe _ index)
  | .receiver _ (.reset _ index) | .receiver _ (.ret
                                      index) | .receiver _ (.cd index) => index.val = 0
  | .receiver _ (.apex _) | .receiver _ .claim => False
  | .selectStation role _ => role.column.val = 0 ∧ role.slot.val = 0
  | .selectReturn .. => False
  | .dispatch role => match role.source with
      | .cbpStation _ _ column _ | .fupStation _ _ column | .fanStation _ column =>
          column.val = 0 ∧ role.index.val = 0
      | _ => False
  | .outgoing role => match role.source with
      | .outStation _ _ _ column _ | .travelStation _ _ _ column
      | .delayStation _ column | .tdmStation _ _ _ _ column | .tdnStation _ _ _ column =>
          column.val = 0 ∧ role.index.val = 0
      | .lift1 .. | .copy .. => role.index.val = 0
      | _ => False

/-- One chosen earlier registered writer/auxiliary source atom. Its owner
is the consumer's owner or is backed by an earlier finite same-history
Commit. This decoration retains cross-owner input writers under HSE, rather
than checking only the chosen positive parent. M3 §§1.3--1.4 and 4.3. -/
structure RegisteredEarlier {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) (entry : history.NonseedOccurrence)
    (consumerOwner : Position 2) (source : AuthSource code hcode hseed) where
  occurrence : history.NonseedOccurrence
  source_eq : (ancestry.registration occurrence).source = source
  earlier : history.rank occurrence < history.rank entry
  decoration : ParentDecoration history entry source.owner consumerOwner

/-- The source recipe's full writer and every actual completed handoff it
uses are bound BEFORE this consuming entry. The seed recipe already stores
its exact literal full-function seed lookup and has no fabricated birth. -/
structure Realized {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) (entry : history.NonseedOccurrence)
    (consumerOwner : Position 2) {target : Stage code} {need : Need}
    (recipe : Recipe code hcode hseed target need) where
  writer : ∀ source, recipe.writer = some source →
    RegisteredEarlier ancestry entry consumerOwner source
  auxiliary : ∀ source ∈ recipe.auxiliary,
    RegisteredEarlier ancestry entry consumerOwner source

/-- Only the finite needs of an already entered source stage are stored.
The consuming entry itself is an actual birth in this history and can be
the current birth; there is no required future exit, winner or FAN fork. -/
structure EntryMaterial {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence)
    (target : Stage code) where
  entry : history.NonseedOccurrence
  sameStage : stage (ancestry.registration entry).source = some target
  first : IsEntry (ancestry.registration entry).source
  at_or_before : history.rank entry ≤ history.rank child
  recipe : ∀ index : Fin (needs hcode hseed target).length,
    Recipe code hcode hseed target ((needs hcode hseed target).get index)
  realized : ∀ index, Realized ancestry entry (ancestry.registration child).source.owner
      (recipe index)

/-- The joint producer supplies these finite actual cuts for every source
stage which has occurred. This is certificate data; its existence theorem
is OPEN, and neither completion nor future compatibility occurs in the type. -/
structure AuthenticatedMaterials {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) where
  material : ∀ (child : history.NonseedOccurrence) (target : Stage code),
    stage (ancestry.registration child).source = some target → EntryMaterial ancestry child target

end SourceMaterial

/-- The fixed construction-specific lineage certificate of M3 §1's five
clauses. Its history is an actual seed production, source/word/frame and
writer records are the closed data above, cross-owner dependencies have
finite earlier Commit atoms, and root ownership covers EVERY exact witness.
It contains no progress, reserve, HSE or future-lift premise. -/
structure SourceCertificate (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (source : (simulator code hcode hseed).State) where
  history : SourceHistory code hcode hseed source
  raw : RawSkeleton history
  ancestry : AuthenticatedAncestry raw
  materials : SourceMaterial.AuthenticatedMaterials ancestry
  roots : DecoderRootOwnership history ancestry.registration

/-- Adm₀ adds exact decoding and decoded owners to the source certificate.
Arbitrary relative endpoints need only `SourceCertificate`: they may still
have undecoded receiver-owned material. M3 §§1 and 4.3. -/
structure LineageCertificate (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (source : (simulator code hcode hseed).State)
    (alpha : (code.system hcode).State) extends SourceCertificate code hcode hseed source where
  decode_eq : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice source.1 = alpha.1
  owner_decoded : ∀ child : history.NonseedOccurrence,
    ∃ tile, alpha.1 (ancestry.registration child).source.owner = some tile

/-- The branch and exact TAKE index of a finite Commit witness. Transport
retains this selection, not merely the existence of some later decode. -/
def witnessSelection {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {source : (simulator code hcode hseed).State}
    {owner : Position 2} {tile : TileType 2 (GluePort code.Label)}
    (witness : ExactDecoderWitness code hcode hseed source owner tile) :
    Option (Fin 4 × Nat) :=
  match witness with
  | .seed .. => none
  | .commit _ _ _ side index _ _ _ _ _ _ _ _ _ => some (side,index)

/-- Access to the particular atom chosen for an occupied Commit cell.
The specialization remains opaque at all consumer record boundaries. -/
@[irreducible] def commitAtom {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {child : history.NonseedOccurrence}
    {owner : Position 2} (commit : DecoratedCommit history child owner)
    (cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
    (member : commit.commit.witness.ContainsCell cell) : history.EarlierAtom child := by
  have dependencies := commit.dependencies
  unfold CommitDependencies at dependencies
  exact dependencies.atom cell member

namespace CertificateTransport

open Tile.Construction.Passes.Out.OutgoingSource

/-- Actual source references and entire physical functions survive a
scheduler change. Numerical comparisons between unrelated births need not. -/
def Atom {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {first last : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed first}
    {nextHistory : SourceHistory code hcode hseed last}
    {child : history.NonseedOccurrence} {nextChild : nextHistory.NonseedOccurrence}
    (f : Nat → Nat) (before : history.EarlierAtom child)
    (after : nextHistory.EarlierAtom nextChild) : Prop :=
  after.ref = before.ref.reindex f ∧ after.position = before.position ∧ after.tile = before.tile

/-- The same finite represented dependency retains its selected decoder
branch/index, target value and every chosen occupied cell atom. Its new
finite past may use a different scheduling of unrelated occurrences.
M3 §4.3 and §5's finite dependency rescheduling. -/
@[irreducible] def Commit {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {first last : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed first}
    {nextHistory : SourceHistory code hcode hseed last}
    {child : history.NonseedOccurrence} {nextChild : nextHistory.NonseedOccurrence}
    {owner nextOwner : Position 2} (f : Nat → Nat)
    (before : DecoratedCommit history child owner)
    (after : DecoratedCommit nextHistory nextChild nextOwner) : Prop :=
  nextOwner = owner ∧ after.commit.targetTile = before.commit.targetTile ∧
  witnessSelection after.commit.witness = witnessSelection before.commit.witness ∧
  after.commit.witness.cells = before.commit.witness.cells ∧
  ∀ (cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
    (oldMember : before.commit.witness.ContainsCell cell)
    (newMember : after.commit.witness.ContainsCell cell),
    Atom f (commitAtom before cell oldMember) (commitAtom after cell newMember)

/-- Same-owner decorations remain same-owner; a chosen earlier Commit is
transported with its actual finite atom references, not replaced freely. -/
def Decoration {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {first last : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed first}
    {nextHistory : SourceHistory code hcode hseed last}
    {child : history.NonseedOccurrence} {nextChild : nextHistory.NonseedOccurrence}
    {parentOwner childOwner nextParentOwner nextChildOwner : Position 2}
    (f : Nat → Nat)
    (before : ParentDecoration history child parentOwner childOwner)
    (after : ParentDecoration nextHistory nextChild nextParentOwner nextChildOwner) : Prop :=
  nextParentOwner = parentOwner ∧ nextChildOwner = childOwner ∧
  match before,after with
  | .same _,.same _ => True
  | .represented oldCommit,.represented newCommit => Commit f oldCommit newCommit
  | _,_ => False

/-- One particular earlier writer or handoff is retained at the mapped
occurrence, together with its cross-owner finite Commit decoration. -/
def Registered {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {first last : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed first}
    {nextHistory : SourceHistory code hcode hseed last}
    {raw : RawSkeleton history} {nextRaw : RawSkeleton nextHistory}
    {ancestry : AuthenticatedAncestry raw} {nextAncestry : AuthenticatedAncestry nextRaw}
    {entry : history.NonseedOccurrence} {nextEntry : nextHistory.NonseedOccurrence}
    {owner nextOwner : Position 2} {source nextSource : AuthSource code hcode hseed}
    (f : Nat → Nat) (occurrence : history.NonseedOccurrence → nextHistory.NonseedOccurrence)
    (before : SourceMaterial.RegisteredEarlier ancestry entry owner source)
    (after : SourceMaterial.RegisteredEarlier nextAncestry nextEntry nextOwner nextSource) : Prop :=
  after.occurrence = occurrence before.occurrence ∧ SourceTransport.Source f source nextSource ∧
  Decoration f before.decoration after.decoration

/-- A finite recipe preserves its writer shape and ordered auxiliary
source list. All its chosen actual writer occurrences and their represented
cross-owner dependencies survive. No old record acquires new dependencies. -/
def Realized {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {first last : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed first}
    {nextHistory : SourceHistory code hcode hseed last}
    {raw : RawSkeleton history} {nextRaw : RawSkeleton nextHistory}
    {ancestry : AuthenticatedAncestry raw} {nextAncestry : AuthenticatedAncestry nextRaw}
    {entry : history.NonseedOccurrence} {nextEntry : nextHistory.NonseedOccurrence}
    {owner nextOwner : Position 2} {target nextTarget : SourceMaterial.Stage code}
    {need nextNeed : SourceMaterial.Need}
    {recipe : SourceMaterial.Recipe code hcode hseed target need}
    {nextRecipe : SourceMaterial.Recipe code hcode hseed nextTarget nextNeed}
    (f : Nat → Nat) (occurrence : history.NonseedOccurrence → nextHistory.NonseedOccurrence)
    (before : SourceMaterial.Realized ancestry entry owner recipe)
    (after : SourceMaterial.Realized nextAncestry nextEntry nextOwner nextRecipe) : Prop :=
  (match recipe.writer,nextRecipe.writer with
   | none,none => True
   | some source,some nextSource => SourceTransport.Source f source nextSource
   | _,_ => False) ∧
  List.Forall₂ (SourceTransport.Source f) recipe.auxiliary nextRecipe.auxiliary ∧
  (∀ oldSource (oldWriter : recipe.writer = some oldSource)
    newSource (newWriter : nextRecipe.writer = some newSource),
    Registered f occurrence (before.writer oldSource oldWriter)
        (after.writer newSource newWriter)) ∧
  ∀ oldSource (oldMember : oldSource ∈ recipe.auxiliary),
    ∃ (newSource : AuthSource code hcode hseed) (newMember : newSource ∈ nextRecipe.auxiliary),
      Registered f occurrence (before.auxiliary oldSource oldMember)
        (after.auxiliary newSource newMember)

/-- A recorded cut preserves the consuming entry and the same finite
ordered guard cells. Each source recipe retains the chosen earlier writer
and finite Commit atoms. Source contexts may reindex their actual references.
M3 §4.3's preservation of an already chosen lineage record. -/
def Material {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {first last : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed first}
    {nextHistory : SourceHistory code hcode hseed last}
    {raw : RawSkeleton history} {nextRaw : RawSkeleton nextHistory}
    {ancestry : AuthenticatedAncestry raw} {nextAncestry : AuthenticatedAncestry nextRaw}
    {child : history.NonseedOccurrence} {nextChild : nextHistory.NonseedOccurrence}
    {target nextTarget : SourceMaterial.Stage code}
    (f : Nat → Nat) (occurrence : history.NonseedOccurrence → nextHistory.NonseedOccurrence)
    (before : SourceMaterial.EntryMaterial ancestry child target)
    (after : SourceMaterial.EntryMaterial nextAncestry nextChild nextTarget) : Prop :=
  after.entry = occurrence before.entry ∧
  SourceMaterial.needs hcode hseed nextTarget = SourceMaterial.needs hcode hseed target ∧
  ∀ (oldIndex : Fin (SourceMaterial.needs hcode hseed target).length)
    (newIndex : Fin (SourceMaterial.needs hcode hseed nextTarget).length),
    newIndex.val = oldIndex.val →
    Realized f occurrence (before.realized oldIndex) (after.realized newIndex)

end CertificateTransport

/-- Inclusion of a chosen actual-history certificate under dependency
rescheduling. Physical aliases, already seen source prefixes, words, frames,
bound choices, actual parent edges, and chosen finite material/Commit atoms
are retained. Unbound SELECT/CBP presentations may refine along their actual
seen prefix. No total order on unrelated old births is frozen.
M3 §§4.3 and 5. -/
structure SourceEmbedding {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {first last : (simulator code hcode hseed).State}
    (before : SourceCertificate code hcode hseed first)
    (after : SourceCertificate code hcode hseed last) where
  history : before.history.Embedding after.history
  occurrence : before.history.NonseedOccurrence → after.history.NonseedOccurrence
  rank_eq : ∀ child, after.history.rank (occurrence child) =
      history.rankMap (before.history.rank child)
  node_eq : ∀ child, after.history.placement (occurrence child) = before.history.placement child
  alias_eq : ∀ child,
    (after.raw.sourceAlias (occurrence child)).val = (before.raw.sourceAlias child).val
  source : ∀ child, SourceTransport.Source history.rankMap
    (before.ancestry.registration child).source
    (after.ancestry.registration (occurrence child)).source
  parent : ∀ child, CertificateTransport.Atom history.rankMap
    (before.raw.parent child).atom (after.raw.parent (occurrence child)).atom
  direction : ∀ child,
    (after.raw.parent (occurrence child)).direction = (before.raw.parent child).direction
  parent_occurrence : ∀ child parent,
    (before.raw.parent child).atom.ref = .birth (before.history.rank parent) →
    (after.raw.parent (occurrence child)).atom.ref = .birth (after.history.rank (occurrence parent))
  parent_decoration : ∀ child parent
    (oldParent : (before.raw.parent child).atom.ref = .birth (before.history.rank parent))
    (newParent : (after.raw.parent (occurrence child)).atom.ref =
      .birth (after.history.rank (occurrence parent))),
    CertificateTransport.Decoration history.rankMap
      (before.ancestry.represented_parent child parent oldParent)
      (after.ancestry.represented_parent (occurrence child) (occurrence parent) newParent)
  material : ∀ child (target : SourceMaterial.Stage code)
    (oldStage : SourceMaterial.stage (before.ancestry.registration child).source = some target),
    ∃ (nextTarget : SourceMaterial.Stage code)
      (newStage : SourceMaterial.stage (after.ancestry.registration (occurrence child)).source =
        some nextTarget),
      CertificateTransport.Material history.rankMap occurrence
        (before.materials.material child target oldStage)
        (after.materials.material (occurrence child) nextTarget newStage)

/-- The same inclusion relation on decoded endpoints. Decoding and owner
membership are certificate clauses, not additional progress in the embedding. -/
def LineageEmb {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {first last : (simulator code hcode hseed).State}
    {alpha beta : (code.system hcode).State}
    (before : LineageCertificate code hcode hseed first alpha)
    (after : LineageCertificate code hcode hseed last beta) : Type :=
  SourceEmbedding before.toSourceCertificate after.toSourceCertificate

/-- The raw seed of an abstract system, without unfolding any concrete
native manifest or simulator construction. -/
theorem seedState_raw {dimension : Nat} {Label : Type*} [DecidableEq Label]
    (system : System dimension Label) : system.seedState.1 = system.seed := rfl

/-- M3 §5: the actual native seed has an empty noninitial history. Its
certificate has no parent, material or owner obligations for future births;
every exact seed witness is backed by that same physical seed centre. -/
def seedLineage (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    LineageCertificate code hcode hseed (simulator code hcode hseed).seedState
      (code.system hcode).seedState := by
  let history : SourceHistory code hcode hseed (simulator code hcode hseed).seedState :=
    .finite [] (.nil _)
  have empty (child : history.NonseedOccurrence) : False := Fin.elim0 child
  let raw : RawSkeleton history := {
    sourceAlias := fun child => (empty child).elim
    parent := fun child => (empty child).elim }
  let ancestry : AuthenticatedAncestry raw := {
    registration := fun child => (empty child).elim
    selected_root := by intro child; exact (empty child).elim
    declared_parent := by intro child; exact (empty child).elim
    source_edge := by intro child; exact (empty child).elim
    represented_parent := by intro child; exact (empty child).elim }
  let materials : SourceMaterial.AuthenticatedMaterials ancestry := {
    material := by intro child; exact (empty child).elim }
  have roots : DecoderRootOwnership history ancestry.registration := by
    intro owner target witness
    refine ⟨?_,?_⟩
    · cases witness with
      | seed center present seed_eq =>
        simpa only [ExactDecoderWitness.NativeSeed,Blocks.extract_apply,seedState_raw]
          using present
      | commit => trivial
    · intro child
      exact (empty child).elim
  exact {
    history := history
    raw := raw
    ancestry := ancestry
    materials := materials
    roots := roots
    decode_eq := by
      simpa only [seedState_raw] using
        (Tile.Construction.Platform.Construction.seed_represented code hcode hseed 0 [])
    owner_decoded := by intro child; exact (empty child).elim }

/-- Every certificate uses an actual seed production and its stipulated
exact represented target. This is a structural fact, not an open theorem. -/
theorem LineageCertificate.typed {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {source : (simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    (certificate : LineageCertificate code hcode hseed source alpha) :
    (simulator code hcode hseed).Producible source ∧
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          source.1 = alpha.1 :=
  ⟨certificate.history.producible,certificate.decode_eq⟩

/-- M1/M2 §4.2 and M3 §4.2's joint chronological producer. It CHOOSES
actual source-parent and material registrations for the given history; it
does not authenticate an arbitrary independently chosen positive parent.
Prior finite Commit decorations are part of the resulting ancestry data. -/
def BirthAuthentication (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source),
    ∃ (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
      Nonempty (SourceMaterial.AuthenticatedMaterials ancestry)

/-- The exact consumed envelope consequences: finite M2 cleanliness and
root ownership for EVERY exact decoder witness in EVERY actual finite or
omega history with its authenticated records. This is not a separate
box-bound predicate or an assumed service world. M1/M2 §4.4; M3 §4.2. -/
def CleanAndRootOwnership (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source)
    (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw)
    (_materials : SourceMaterial.AuthenticatedMaterials ancestry),
    DecoderRootOwnership history ancestry.registration ∧
      ((simulator code hcode hseed).FiniteProduces (simulator code hcode hseed).seedState source →
        (representation code hcode hseed).MapsCleanly Tile.Construction.Encoding.GridLayout.slice
            source.1)

/-- M3 §4.3: extend the GIVEN certificate along an arbitrary actual relative
production, preserving its old records with dependency rescheduling. The
endpoint need not satisfy Adm0; it can retain undecoded receiver material. -/
def RelativeExtension (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ {source finish : (simulator code hcode hseed).State}
    (certificate : SourceCertificate code hcode hseed source),
    (simulator code hcode hseed).Produces source finish →
    ∃ nextCertificate : SourceCertificate code hcode hseed finish,
      Nonempty (SourceEmbedding certificate nextCertificate)

end

end Tile.Construction.Passes.Cbp.Adm0


