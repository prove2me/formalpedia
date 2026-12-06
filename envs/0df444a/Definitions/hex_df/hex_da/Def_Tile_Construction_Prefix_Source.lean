-- Prove2me | Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
-- name    : Tile_Construction_Prefix_Source
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:18:38.739395+00:00
-- url     : https://prove2.me/theorems/dfdac2ad-23a8-50ed-99dd-2c6fa675150e
-- title:
--   Tile.Construction.Prefix.Source
-- statement:
--   Closed native source roles, actual registrations and rank transport.
--
--   Definition layer of module `Tile.Construction.Prefix.Source` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Source.lean

import Definitions.hex_33.hex_f9.Def_Tile_Construction_Prefix_DecoderWitness
import Definitions.hex_bd.hex_26.Def_Tile_Construction_Prefix_ProbeTailDrivers
import Definitions.hex_db.hex_eb.Def_Tile_Construction_Native_ExecutableCompiler_part2_grp

set_option autoImplicit false

namespace Tile.Construction.Prefix.Source

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Prefix.DecoderWitness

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

/-- SELECT has the actual H.sel initial index 3. Unlike an OUT column,
its rooted input is the receiver's selected payload. The source path keeps
every previous output bit, while the current row is only a physical alias
until an actual `Mode.choice` occurrence has bound it. CP6 I1--I2. -/
abbrev SelectColumn (side : Fin 4) (odd : Bool) (word : List Bool)
    (column : Fin word.length) :=
  Tile.Construction.Passes.Out.OutgoingSource.CbpColumn side odd 3 word column

/-- A source-indexed SELECT station atom. No future choice is imposed by
the row field: the pending successor below may refine that physical alias
while preserving the complete prefix that has already occurred. -/
structure SelectStationRole where
  word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion
  side : Fin 4
  odd : Bool
  column : Fin word.bits.length
  trace : SelectColumn side odd word.bits column
  slot : Fin ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots trace.row.b
      trace.row.bp).length
  frame : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame
  frame_eq : frame.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side

namespace SelectStationRole

/-- The scalar role is evaluated by the same actual CBP source constructor
as the installed family, including the post-elbow odd path. -/
def station (r : SelectStationRole) : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole :=
  ⟨r.side,r.odd,r.trace.row,r.trace.row_mem,r.slot⟩

def localPosition (r : SelectStationRole) : Position 3 :=
  Position.translate
    (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
        r.column.val)
    r.station.localPosition

def position (r : SelectStationRole) : Position 3 := r.frame.place r.localPosition

def tile (r : SelectStationRole) : TileType 3 (GluePort String) := r.station.fullTile

def predecessorPosition (r : SelectStationRole) : Position 3 :=
  r.frame.place (Position.translate
    (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
        r.column.val)
    r.station.predecessorPosition)

/-- The cut is computed from the actual read/write shape. In particular
the read-one choice index is not replaced by the read-zero index 8. -/
def choiceReached (r : SelectStationRole) : Bool :=
  (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.trace.row.b
      r.trace.row.bp).take
    (r.slot.val+1)).any (fun slot => decide (slot.2.2 =
        Tile.Construction.Select.Select.Mode.choice))

/-- The whole physical prefix includes coordinates and complete six-face
functions. This is the immutable object used when a pending alias refines. -/
def sourcePrefix (r : SelectStationRole) :
    List (Position 3 × TileType 3 (GluePort String)) :=
  let D := Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd
  ((D.slots r.trace.row.b r.trace.row.bp).take (r.slot.val+1)).map fun slot =>
    (r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      slot.1),
      Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex r.side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell r.side (r.odd,l))
          (D.tile slot.2.1 r.trace.row)))

/-- A post-choice record names the actual choice atom in this same source
column. Prefix readers carry no prospective choice reference. -/
def ChoiceBinding {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    (r : SelectStationRole) (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) (choice : Option
        Tile.Construction.Passes.Out.OutgoingSource.EntryRef) : Prop :=
  match choice with
  | none => r.choiceReached = false
  | some ref =>
    ∃ (i : Fin ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots
        r.trace.row.b r.trace.row.bp).length),
      i.val ≤ r.slot.val ∧
      let role : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole :=
        ⟨r.side,r.odd,r.trace.row,r.trace.row_mem,i⟩
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.trace.row.b
          r.trace.row.bp).get i).2.2 =
          Tile.Construction.Select.Select.Mode.choice ∧
      history.Binds ref
        (r.frame.place (Position.translate
          (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd
              r.word.bits.length r.column.val)
          role.localPosition)) role.fullTile ∧
      (history.Earlier ref child ∨ ref = .birth (history.rank child))

/-- Refinement before choice preserves the same past output/control and
every already registered physical atom, rather than a future written bit. -/
def PendingRefinement (before after : SelectStationRole) : Prop :=
  before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
  before.frame = after.frame ∧ before.column.val = after.column.val ∧
  before.trace.state = after.trace.state ∧
  before.trace.writtenPrefix = after.trace.writtenPrefix ∧
  before.choiceReached = false ∧ before.sourcePrefix = after.sourcePrefix.take (before.slot.val+1)

end SelectStationRole

/-- SELECT's final extra and keyed return retain the actual final column
and row. The shared evaluator handles every source key, not only one
successful dispatch case. Their SA reference is already bound. -/
structure SelectReturnRole where
  word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion
  side : Fin 4
  odd : Bool
  frame : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame
  frame_eq : frame.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side
  exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd 3
  extra : Bool
  index : Fin (if extra then exit.extraMoves else exit.returnMoves).length

namespace SelectReturnRole

def moves (r : SelectReturnRole) : List Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  if r.extra then r.exit.extraMoves else r.exit.returnMoves

def localMove (r : SelectReturnRole) : Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
    r.moves.get r.index

def position (r : SelectReturnRole) : Position 3 := r.frame.place r.localMove.1

def tile (r : SelectReturnRole) : TileType 3 (GluePort String) := r.localMove.2

/-- Extra is supplied by the preceding final station fork. The structural
body omits that extra, so its first predecessor is the extra at (31,2,0). -/
def predecessorLocal (r : SelectReturnRole) : Position 3 :=
  if h : r.index.val = 0 then
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin r.word.bits.length
      (r.word.bits.length-1)) (if r.extra then Tile.Checker.TreeStock.pos 31 1 0
        else Tile.Checker.TreeStock.pos 31 2 0)
  else (r.moves.get ⟨r.index.val-1,by
    have bound : r.index.val < r.moves.length := by
      simpa only [moves] using r.index.isLt
    omega⟩).1

def predecessorPosition (r : SelectReturnRole) : Position 3 := r.frame.place r.predecessorLocal

end SelectReturnRole

/-- Closed local SELECT source edges. A pending row may refine only while
the whole old physical prefix remains fixed. A new column starts from the
actual preceding transition, with its observed written prefix retained. -/
inductive SelectStationEdge : SelectStationRole → SelectStationRole → Prop
  | serial (before after : SelectStationRole)
      (word : before.word = after.word) (side : before.side = after.side)
      (odd : before.odd = after.odd) (frame : before.frame = after.frame)
      (column : before.column.val = after.column.val) (row : before.trace.row = after.trace.row)
      (control : before.trace.state = after.trace.state)
      (written : before.trace.writtenPrefix = after.trace.writtenPrefix)
      (next : after.slot.val = before.slot.val+1) : SelectStationEdge before after
  | pending (before after : SelectStationRole)
      (refinement : before.PendingRefinement after)
      (next : after.slot.val = before.slot.val+1) : SelectStationEdge before after
  | nextColumn (before after : SelectStationRole)
      (word : before.word = after.word) (side : before.side = after.side)
      (odd : before.odd = after.odd) (frame : before.frame = after.frame)
      (last : before.slot.val+1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
          before.odd).slots
        before.trace.row.b before.trace.row.bp).length)
      (first : after.slot.val = 0) (column : after.column.val = before.column.val+1)
      (control : after.trace.state = before.trace.row.t)
      (written : after.trace.writtenPrefix = before.trace.writtenPrefix ++ [before.trace.row.bp]) :
      SelectStationEdge before after

/-- Final fork to the actual extra is a separate source edge; no inverse
of a public reset label is used to choose its row or key. -/
def SelectStationToReturn (before : SelectStationRole) (after : SelectReturnRole) : Prop :=
  before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
  before.frame = after.frame ∧ before.column.val = after.exit.column.val ∧
  before.trace.row = after.exit.trace.row ∧
  before.trace.state = after.exit.trace.state ∧
  before.trace.writtenPrefix = after.exit.trace.writtenPrefix ∧
  before.slot.val+1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
      before.odd).slots
    before.trace.row.b before.trace.row.bp).length ∧ after.extra = true ∧ after.index.val = 0

/-- Return steps retain the exact final source row/key and full frame.
The extra-to-body edge is distinguished from an interior serial edge. -/
def SelectReturnEdge (before after : SelectReturnRole) : Prop :=
  before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
  before.frame = after.frame ∧ before.exit.column.val = after.exit.column.val ∧
  before.exit.trace.row = after.exit.trace.row ∧ before.exit.key = after.exit.key ∧
  before.exit.trace.state = after.exit.trace.state ∧
  before.exit.trace.writtenPrefix = after.exit.trace.writtenPrefix ∧
  ((before.extra = after.extra ∧ after.index.val = before.index.val+1) ∨
    (before.extra = true ∧ after.extra = false ∧
      before.index.val+1 = before.moves.length ∧ after.index.val = 0))

/-- An already bound choice never changes on an internal source edge.
The only new reference is the currently observed choice birth itself;
entering the next column instead resets the pending choice to `none`. -/
def SelectChoiceStep (oldChoice newChoice : Option
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (newBirth : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (nextColumn : Bool) : Prop :=
  if nextColumn then newChoice = none
  else match oldChoice with
    | none => newChoice = none ∨ newChoice = some newBirth
    | some ref => newChoice = some ref

/-- The actual singleton input fixes all initial branch data. No separate
word, productive-side mask, seed origin or chosen target tile is supplied. -/
abbrev nativeSeedInput (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1) :=
  Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed

/-- Initial branch k is already part of the literal native seed. Its
residue gate is not an invented noninitial TDN production. -/
def seedQ6GatePosition (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1)
    (branch : Fin 4) : Position 3 :=
  Tile.Construction.Seed.MacroSeedDecode.placeR5 code.tiles.length
      (nativeSeedInput code hseed).origin
    (Tile.Construction.Seed.MacroSeedCensus.rho branch
      (Tile.Construction.Seed.Columns.gateCell (Tile.Construction.Seed.MacroSeedLane.resOrigin
          code.tiles.length)))

/-- Entry frames are based at the first Q6 station. Source station origins
in the Q6 driver remain suffix-indexed and are rebased explicitly below. -/
def seedQ6FirstFrame (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1)
    (branch : Fin 4) : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame :=
  ⟨Tile.Construction.Seed.MacroSeedDecode.placeR5 code.tiles.length
      (nativeSeedInput code hseed).origin
      (Tile.Construction.Seed.MacroSeedCensus.rho branch (Position.translate
        (Tile.Construction.Seed.MacroSeedLane.resOrigin code.tiles.length)
            (Tile.Checker.TreeStock.pos 0 17 0))),
    Tile.Construction.Seed.MacroSeedLane.sideIdx branch⟩

/-- This version is rooted in the actual initialized gate and carries the
corresponding emitted branch word. Its sender is the actual seed block. -/
def seedQ6Word (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (branch : Fin 4) :
        Tile.Construction.Passes.Out.OutgoingSource.WordVersion :=
  ⟨(nativeSeedInput code hseed).origin,.seed (seedQ6GatePosition code hseed branch),0,0,
    (nativeSeedInput code hseed).words hcode branch⟩

/-- The receiving block is the neighbour served by this actual initialized
branch, not the sender block in which the seed centre lies. -/
def seedQ6Receiver (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1)
    (branch : Fin 4) : Position 2 :=
  Tile.Construction.Model.ServiceInstallLayout.destination
    ((nativeSeedInput code hseed).origin,Tile.Construction.Seed.MacroSeedLane.sideIdx branch)

/-- Native initial HEAD is odd. The full reader function is the actual
source reader constructor followed by its installed spelling and frame. -/
def seedQ6Reader (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1)
    (branch : Fin 4) : TileType 3 (GluePort String) :=
  Tile.Construction.Frames.Frozen.tile (seedQ6FirstFrame code hseed branch).turn
    (Tile.Construction.Prefix.Spelling.physicalSpell
      (Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu))

/-- An initialized Q6 anchor uses the actual productive branch, literal
seed lookup and positive gate/HEAD seam. Other entry material is registered
from the same literal branch, rather than inferred from a public glue name.
M3 §4.2's initial-source alternative. -/
structure SeedQ6Anchor (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) where
  branch : Fin 4
  active : (nativeSeedInput code hseed).mask hcode branch = true
  gateTile : TileType 3 (GluePort String)
  gate_present : (simulator code hcode hseed).seed (seedQ6GatePosition code hseed branch) =
    some gateTile
  gate_port : ∃ g : String, gateTile Tile.Checker.TreeStock.zp = some g ∧
    seedQ6Reader code hseed branch Tile.Checker.TreeStock.zm = some g

/-- The structural Q6 controller run on one retained input version.
Both output and control are computed from the actual input prefix, as required
by CP6 `native-station-invariant.md` I2 and the kind ledger §2. -/
def q6Run : Tile.Construction.Prefix.State.State → List Bool → List Bool ×
    Tile.Construction.Prefix.State.State
  | state, [] => ([],state)
  | state, bit :: rest =>
      let result := Tile.Construction.Prefix.Transition.step state bit
      let tail := q6Run result.2 rest
      (result.1 :: tail.1,tail.2)

/-- The exact installed parity-specific bit piece before the outer frame.
The even BACKWRITE is its own repaired source; the odd piece uses its original
source serializer. Neither is replaced by the other parity's route. -/
def q6SourcePiece (odd : Bool) (state : Tile.Construction.Prefix.State.State) (bit : Bool) :
    List (Position 3 × TileType 3 (GluePort String)) :=
  if odd then (Tile.Construction.Prefix.Station.stationPiece true state bit).map
    (fun qt => (qt.1,Tile.Construction.Prefix.Spelling.physicalSpell qt.2))
  else Tile.Construction.Prefix.EvenStation.stationPiece state bit

/-- State before a bit is fixed by the same retained raw input version. -/
def q6StateBefore (word : List Bool) (column : Nat) : Tile.Construction.Prefix.State.State :=
  (q6Run .head (word.take column)).2

/-- Fixed source numerics remain symbolic in dependent source-role bounds.
These are the installed scale functions, not independently supplied values. -/
@[irreducible] def receiverC (n : Nat) : Nat := Tile.Construction.Model.PayloadScale.r5C n

@[irreducible] def receiverM (n : Nat) : Nat := Tile.Construction.Model.PayloadScale.r5M n

@[irreducible] def receiverHeight (n : Nat) : Nat := Tile.Construction.Model.Scale.heightR5 n

@[irreducible] def receiverProbe (n : Nat) : List Bool :=
    (Tile.Construction.Model.Params.ofTargetSize n).probeDs

/-- Conditional receiver source data, anchored at one original HEAD.
All widths, counter bounds and subsequent probe words come from the fixed
target size and the same delivered field record. Its global authentic
realization is an output of the joint sender/material theorem, not a raw
pre-sender premise. M1/M2 §§2--3; M3 §1 clauses 2--3. -/
structure ReceiverContext (code : CanonicalTargetCode 2) where
  receiver : Position 2
  side : Fin 4
  original : Tile.Construction.Passes.Out.OutgoingSource.WordVersion
  gate : Tile.Construction.Passes.Out.OutgoingSource.EntryRef
  head : Tile.Construction.Passes.Out.OutgoingSource.EntryRef
  fields : Tile.Construction.Prefix.ReaderChainJoin.DeliveredInput (receiverC code.tiles.length)
    (receiverM code.tiles.length)
  word_eq : original.bits = fields.word
  sender_eq : original.sender = (Tile.Construction.Model.ServiceInstallLayout.incoming receiver
      side).1
  shape : Tile.Construction.Model.PayloadScale.R5Shape code.tiles.length fields.counter0
      fields.fields fields.body fields.ds
  probe_eq : fields.ds = receiverProbe code.tiles.length

namespace ReceiverContext

variable {code : CanonicalTargetCode 2}

def C (_ : ReceiverContext code) : Nat := receiverC code.tiles.length

def M (_ : ReceiverContext code) : Nat := receiverM code.tiles.length

def height (_ : ReceiverContext code) : Nat := receiverHeight code.tiles.length

def retWidth (r : ReceiverContext code) : Nat := r.M+1

def cdWidth (r : ReceiverContext code) : Nat := r.C-r.M

/-- The lane placement is the actual incoming edge's affine frame. It is
not recovered from an arbitrary occupied tile's macroblock. -/
def place (r : ReceiverContext code) (p : Position 3) : Position 3 :=
  Tile.Construction.Intake.Lane.laneCell code.tiles.length
      (Tile.Construction.Model.ServiceInstallLayout.incoming r.receiver r.side) p

def turn (r : ReceiverContext code) : Fin 4 := r.side+2

def firstFrame (r : ReceiverContext code) :
    Tile.Construction.Passes.Out.OutgoingSource.NativeFrame :=
  ⟨r.place 0,r.turn⟩

def gatePosition (r : ReceiverContext code) : Position 3 :=
  r.place (Tile.Checker.TreeStock.pos (-1) 1 0)

def headPosition (r : ReceiverContext code) : Position 3 :=
  r.place (Tile.Checker.TreeStock.pos (-1) 1 1)

/-- The selector reads the genuine source output N(v), with no second
publication or inversion of a minimized control identifier. -/
def workingWord (r : ReceiverContext code) : List Bool := (q6Run .head r.original.bits).1

/-- Receiver-owned normalization establishes a new retained word version
rooted at this actual HEAD; the incoming sender remains in `original`. -/
def selectWord (r : ReceiverContext code) :
    Tile.Construction.Passes.Out.OutgoingSource.WordVersion :=
  ⟨r.receiver,r.head,r.original.job,r.original.version+1,r.workingWord⟩

/-- The initial native Q6 row is odd. Its first-station rebase calls the
actual suffix-indexed driver origin, rather than assuming a forward pitch. -/
@[irreducible] def q6Moves (r : ReceiverContext code) (column : Fin r.original.bits.length) :
    List Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  let state := q6StateBefore r.original.bits column.val
  let offset := Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
      Tile.Construction.Prefix.PrefixReader.q6serDriver
    r.original.bits.length column.val
  (q6SourcePiece true state (r.original.bits.get column)).map fun move =>
    (r.place (Position.translate offset move.1),Tile.Construction.Frames.Frozen.tile r.turn move.2)

/-- One canonical full CHAIN script owns working reset, periodic return
and seal. Its unplaced X exit belongs to PROBE, so it is excluded here. -/
@[irreducible] def chainMoves (r : ReceiverContext code) :
    List Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  (Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS r.side r.C r.M).map fun move =>
      (r.place move.1,move.2)

def probeWord (r : ReceiverContext code) (row : Nat) : List Bool :=
  Tile.Construction.Probe.Word.probeWord (Tile.Construction.Probe.Word.rowWord r.fields.ds row)

@[irreducible] def probeMoves (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) (row : Fin (r.height+1)) :
        List Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  ((Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS r.side r.C r.M r.fields.ds
      row.val).passSchedule
    (simulator code hcode hseed) Tile.Construction.Prefix.ProbeState.State.head
        (r.probeWord row.val)).map
      fun placement => (r.place placement.position,placement.tile)

/-- Only rows strictly below the original countdown height have a reset.
The final reset exit remains the next PROBE row's first placement. -/
@[irreducible] def resetMoves (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) (row : Fin r.height) : List
        Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  (Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS (simulator code hcode hseed)
    (Tile.Construction.Probe.RowFrame.rowOffset r.C r.M r.fields.ds row.val) r.side
        (Tile.Construction.Probe.RowFrame.rowParity row.val)
    (Tile.Construction.Probe.RowFrame.probeTail r.fields.ds row.val).length).map
      fun placement => (r.place placement.position,placement.tile)

/-- The actual new-index centre is obtained from generic R5CodeData
geometry. No old-platform code-data wrapper is used. -/
def centre (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) : Position 3 :=
  Tile.Construction.Seed.MacroSeedDecode.centreCell (data code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice r.receiver

/-- RET's pure affine constructor works with the new centre and the
source-derived ruler dimensions; the old typed `frameN D` is unnecessary. -/
def retFrame (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) : Tile.Construction.Family.FamNativeIntake.AffineFrame :=
  Tile.Construction.Return.RetNativeJ.retFrame (r.centre hcode hseed) 2 r.side r.retWidth r.height

def apexMove (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) (index : Fin 55) :
        Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  (Position.translate (r.centre hcode hseed)
    (Tile.Construction.Return.RetNativeJ.rotP 2 r.side
        (Tile.Construction.Intake.TailConcrete.apexOff index)),
    Tile.Construction.Intake.TailConcrete.apexTile r.side
      (Tile.Construction.Prefix.ProbeTailDrivers.bitOf (Tile.Construction.Probe.RowFrame.rowParity
          r.height)) index)

def claimTile (r : ReceiverContext code) : TileType 3 (GluePort String) :=
  Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
      (r.side,.claim))

@[irreducible] def retMoves (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) : List Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  Tile.Construction.Return.RetNativeJ.schedR (r.retFrame hcode hseed)
      (Tile.Construction.Return.RetResidue.fS 2 r.side) r.retWidth r.height

/-- The actual C'/D' frame is RET composed with the literal source offset
(-32k,0,14), preserving the KONN/full-tile seam. -/
def cdPlace (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) (p : Position 3) : Position 3 :=
  (r.retFrame hcode hseed).ρ (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
      r.cdWidth) p)

/-- The gate is owned by this CD list. Its SELECT LU exit is not included. -/
@[irreducible] def cdMoves (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) : List Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  (Tile.Construction.Return.CdNativeJ.cdFullJ (Tile.Construction.Native.BoardS.nativeCd r.side)
      (r.cdPlace hcode hseed) r.cdWidth).map
    Prod.fst

def selectSide (r : ReceiverContext code) : Fin 4 :=
    Tile.Construction.Seed.MacroSeedLane.sideIdx (2+r.side)

def selectFrame (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame :=
  ⟨r.cdPlace hcode hseed 0,2+r.side⟩

end ReceiverContext

/-- The receiver role language contains bounded lookups in the actual
source lists. Unfinished or losing intake prefixes remain valid roles;
there is no completion, reserve or future winner in this index type. -/
inductive ReceiverRole {code : CanonicalTargetCode 2} (hcode : code.Valid)
    (hseed : code.seed.length = 1) (context : ReceiverContext code) where
  | q6 (column : Fin context.original.bits.length) (index : Fin (context.q6Moves column).length)
  | chain (index : Fin context.chainMoves.length)
  | probe (row : Fin (context.height+1)) (index : Fin (context.probeMoves hcode hseed row).length)
  | reset (row : Fin context.height) (index : Fin (context.resetMoves hcode hseed row).length)
  | apex (index : Fin 55)
  | claim
  | ret (index : Fin (context.retMoves hcode hseed).length)
  | cd (index : Fin (context.cdMoves hcode hseed).length)

/-- Source evaluation returns both the exact absolute site and all six
installed faces. Membership in a source list asserts no actual birth. -/
def ReceiverRole.move {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {context : ReceiverContext code} :
    ReceiverRole hcode hseed context → Tile.Construction.Passes.Out.OutgoingSource.StringMove
  | .q6 column index => (context.q6Moves column).get index
  | .chain index => context.chainMoves.get index
  | .probe row index => (context.probeMoves hcode hseed row).get index
  | .reset row index => (context.resetMoves hcode hseed row).get index
  | .apex index => context.apexMove hcode hseed index
  | .claim => (context.centre hcode hseed,context.claimTile)
  | .ret index => (context.retMoves hcode hseed).get index
  | .cd index => (context.cdMoves hcode hseed).get index

/-- The exact receiver source graph follows the same anchored job. Each
boundary names only two actually indexed roles; none asserts that an
unfinished source piece eventually reaches its exit or wins the centre. -/
inductive ReceiverEdge {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {context : ReceiverContext code} :
    ReceiverRole hcode hseed context → ReceiverRole hcode hseed context → Prop
  | q6 (c : Fin context.original.bits.length) (i j : Fin (context.q6Moves c).length)
      (next : j.val = i.val+1) : ReceiverEdge (.q6 c i) (.q6 c j)
  | q6Column (c d : Fin context.original.bits.length)
      (i : Fin (context.q6Moves c).length) (j : Fin (context.q6Moves d).length)
      (column : d.val = c.val+1) (last : i.val+1 = (context.q6Moves c).length)
      (first : j.val = 0) : ReceiverEdge (.q6 c i) (.q6 d j)
  | q6Chain (c : Fin context.original.bits.length) (i : Fin (context.q6Moves c).length)
      (j : Fin context.chainMoves.length) (column : c.val+1 = context.original.bits.length)
      (last : i.val+1 = (context.q6Moves c).length) (first : j.val = 0) :
      ReceiverEdge (.q6 c i) (.chain j)
  | chain (i j : Fin context.chainMoves.length) (next : j.val = i.val+1) :
      ReceiverEdge (.chain i) (.chain j)
  | chainProbe (i : Fin context.chainMoves.length) (row : Fin (context.height+1))
      (j : Fin (context.probeMoves hcode hseed row).length)
      (last : i.val+1 = context.chainMoves.length) (zero : row.val = 0) (first : j.val = 0) :
      ReceiverEdge (.chain i) (.probe row j)
  | probe (row : Fin (context.height+1)) (i j : Fin (context.probeMoves hcode hseed row).length)
      (next : j.val = i.val+1) : ReceiverEdge (.probe row i) (.probe row j)
  | probeReset (row : Fin (context.height+1)) (reset : Fin context.height)
      (i : Fin (context.probeMoves hcode hseed row).length)
      (j : Fin (context.resetMoves hcode hseed reset).length)
      (same : reset.val = row.val) (last : i.val+1 = (context.probeMoves hcode hseed row).length)
      (first : j.val = 0) : ReceiverEdge (.probe row i) (.reset reset j)
  | reset (row : Fin context.height) (i j : Fin (context.resetMoves hcode hseed row).length)
      (next : j.val = i.val+1) : ReceiverEdge (.reset row i) (.reset row j)
  | resetProbe (reset : Fin context.height) (row : Fin (context.height+1))
      (i : Fin (context.resetMoves hcode hseed reset).length)
      (j : Fin (context.probeMoves hcode hseed row).length) (next : row.val = reset.val+1)
      (last : i.val+1 = (context.resetMoves hcode hseed reset).length) (first : j.val = 0) :
      ReceiverEdge (.reset reset i) (.probe row j)
  | probeApex (row : Fin (context.height+1))
      (i : Fin (context.probeMoves hcode hseed row).length) (apex : Fin 55)
      (terminal : row.val = context.height)
      (last : i.val+1 = (context.probeMoves hcode hseed row).length) (first : apex.val = 0) :
      ReceiverEdge (.probe row i) (.apex apex)
  | apex (i j : Fin 55) (next : j.val = i.val+1) : ReceiverEdge (.apex i) (.apex j)
  | claim (i : Fin 55) (tip : i.val = 54) : ReceiverEdge (.apex i) .claim
  | claimRet (i : Fin (context.retMoves hcode hseed).length) (first : i.val = 0) :
      ReceiverEdge .claim (.ret i)
  | ret (i j : Fin (context.retMoves hcode hseed).length) (next : j.val = i.val+1) :
      ReceiverEdge (.ret i) (.ret j)
  | retCd (i : Fin (context.retMoves hcode hseed).length)
      (j : Fin (context.cdMoves hcode hseed).length)
      (last : i.val+1 = (context.retMoves hcode hseed).length) (first : j.val = 0) :
      ReceiverEdge (.ret i) (.cd j)
  | cd (i j : Fin (context.cdMoves hcode hseed).length) (next : j.val = i.val+1) :
      ReceiverEdge (.cd i) (.cd j)

/-- Native occurrence vocabulary after material authentication. Static
all-stock roles are separate: no native word-run subset replaces C*'s
complete control/read/key domains. -/
inductive AuthSource (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) where
  | receiver (context : ReceiverContext code) (role : ReceiverRole hcode hseed context)
  | selectStation (role : SelectStationRole) (choice :
      Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
  | selectReturn (role : SelectReturnRole) (choice :
      Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
  | dispatch (role : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
  | outgoing (role : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)

namespace AuthSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

def move : AuthSource code hcode hseed → Tile.Construction.Passes.Out.OutgoingSource.StringMove
  | .receiver _ role => role.move
  | .selectStation role _ => (role.position,role.tile)
  | .selectReturn role _ => (role.position,role.tile)
  | .dispatch role => (role.position,role.tile)
  | .outgoing role => (role.position,role.tile)

/-- Ownership is computed from the source root. In particular a delivery's
outgoing sender is not substituted for the next receiver's anchored block. -/
def owner : AuthSource code hcode hseed → Position 2
  | .receiver context _ => context.receiver
  | .selectStation role _ => role.word.sender
  | .selectReturn role _ => role.word.sender
  | .dispatch role => role.owner
  | .outgoing role => role.owner

/-- Actual-history binding of choice references is additional to the exact
whole-node equality, not a consequence of a station label's appearance. -/
def ChoiceBound {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish) (child : history.NonseedOccurrence) :
    AuthSource code hcode hseed → Prop
  | .receiver _ _ => True
  | .selectStation role choice => role.ChoiceBinding history child choice
  | .selectReturn role choice =>
      role.exit.choiceBinding role.frame choice (simulator code hcode hseed).seed history.lookup ∧
        history.Earlier choice child
  | .dispatch role =>
      role.ref = .birth (history.rank child) ∧
      role.ChoiceBinding (simulator code hcode hseed).seed history.lookup ∧
      ∀ ref, role.choice = some ref → history.Earlier ref child ∨ ref = role.ref
  | .outgoing role =>
      role.ref = .birth (history.rank child) ∧
      role.ChoiceBinding (simulator code hcode hseed).seed history.lookup ∧
      ∀ ref, role.choice = some ref → history.Earlier ref child ∨ ref = role.ref

/-- Native HEAD constructor in this context's fixed entry frame. -/
def receiverHeadTile (context : ReceiverContext code) : TileType 3 (GluePort String) :=
  Tile.Construction.Frames.Frozen.tile context.turn (Tile.Construction.Prefix.Spelling.physicalSpell
    (Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu))

/-- Stored HEAD references denote the actual same-source HEAD occurrence,
at or before the current birth. A public HEAD-looking label is insufficient. -/
def RootBound {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish) (child : history.NonseedOccurrence) :
    AuthSource code hcode hseed → Prop
  | .receiver context role =>
      (∃ head : history.NonseedOccurrence,
        context.head = .birth (history.rank head) ∧ history.rank head ≤ history.rank child ∧
        (history.placement head).position = context.headPosition ∧
        (history.placement head).tile = receiverHeadTile context) ∧
      (match role with
        | .q6 column index =>
            column.val = 0 → index.val = 0 → context.head = .birth (history.rank child)
        | _ => True)
  | _ => True

/-- The source's declared parent reference is immutable where its source
record contains one. Receiver/SELECT local edges determine their parents
through the separate exact source graph below. -/
def DeclaredParent (parent : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    AuthSource code hcode hseed → Prop
  | .dispatch role => role.parent = parent
  | .outgoing role => role.parent = parent
  | _ => True

/-- The only initial native source entry is an actual exposed seed gate
and its odd Q6 HEAD. This preserves the literal word, side and full affine
frame. No diagnostic DRP or arbitrary source root is relabelled initial. -/
def Initial (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    AuthSource code hcode hseed → Prop
  | .receiver context (.q6 column index) =>
      ∃ anchor : SeedQ6Anchor code hcode hseed,
        context.original = seedQ6Word code hcode hseed anchor.branch ∧
        context.receiver = seedQ6Receiver code hseed anchor.branch ∧
        context.side = Tile.Construction.Model.ServiceInstallLayout.opp
            (Tile.Construction.Seed.MacroSeedLane.sideIdx anchor.branch) ∧
        context.firstFrame = seedQ6FirstFrame code hseed anchor.branch ∧
        context.gate = .seed (seedQ6GatePosition code hseed anchor.branch) ∧
        parent = context.gate ∧ context.head = self ∧ column.val = 0 ∧ index.val = 0
  | _ => False

end AuthSource

/-- Complete native source joins. Every constructor is a literal source
edge or handoff between already specified source pieces. It supplies no
birth, completion, compatibility or progress theorem. -/
inductive AuthSourceEdge {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1}
        (childRef : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    AuthSource code hcode hseed → AuthSource code hcode hseed → Prop
  | receiver (context : ReceiverContext code) (before after : ReceiverRole hcode hseed context)
      (edge : ReceiverEdge before after) :
      AuthSourceEdge childRef (.receiver context before) (.receiver context after)
  | receiverSelect (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length) (after : SelectStationRole)
      (last : index.val+1 = (context.cdMoves hcode hseed).length)
      (word : after.word = context.selectWord) (side : after.side = context.selectSide)
      (parity : after.odd = false) (frame : after.frame = context.selectFrame hcode hseed)
      (column : after.column.val = 0) (first : after.slot.val = 0) :
      AuthSourceEdge childRef (.receiver context (.cd index)) (.selectStation after none)
  | selectStation (before after : SelectStationRole)
      (oldChoice newChoice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
      (edge : SelectStationEdge before after)
      (choice : SelectChoiceStep oldChoice newChoice childRef
        (decide (before.column.val ≠ after.column.val))) :
      AuthSourceEdge childRef (.selectStation before oldChoice) (.selectStation after newChoice)
  | selectReset (before : SelectStationRole) (after : SelectReturnRole)
      (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
          (edge : SelectStationToReturn before after) :
      AuthSourceEdge childRef (.selectStation before (some choice)) (.selectReturn after choice)
  | selectReturn (before after : SelectReturnRole) (choice :
      Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
      (edge : SelectReturnEdge before after) :
      AuthSourceEdge childRef (.selectReturn before choice) (.selectReturn after choice)
  | selectDispatch (before : SelectReturnRole) (choice :
      Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
      (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
      (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
      (phase : Fin (root.content.n+1)) (column : Fin (root.phaseWord phase.val).bits.length)
      (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
          (root.phaseParity phase.val)
        (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
      (piece : after.source = .cbpStation root phase column trace)
      (body : before.extra = false) (last : before.index.val+1 = before.moves.length)
      (word : root.word.bits = before.exit.output) (sender : root.word.sender = before.word.sender)
      (job : root.word.job = before.word.job) (version : root.word.version = before.word.version+1)
      (anchor : root.word.anchor = root.selected) (side : root.side = before.side)
      (parity : root.parity = before.odd) (frame : root.frame = before.frame)
      (phaseZero : phase.val = 0) (columnZero : column.val = 0)
      (first : after.index.val = 0) (pending : after.choice = none) :
      AuthSourceEdge childRef (.selectReturn before choice) (.dispatch after)
  | dispatch (before after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
      (edge : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor before after) :
      AuthSourceEdge childRef (.dispatch before) (.dispatch after)
  | dispatchOutgoing (before : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
      (after : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
      (edge : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingSuccessor before after) :
      AuthSourceEdge childRef (.dispatch before) (.outgoing after)
  | outgoing (before after : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
      (edge : Tile.Construction.Passes.Out.OutgoingSource.SourceSuccessor before after) :
      AuthSourceEdge childRef (.outgoing before) (.outgoing after)
  | outgoingReceiver (before : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
      (context : ReceiverContext code)
      (column : Fin context.original.bits.length) (index : Fin (context.q6Moves column).length)
      (target : before.source.handoff before.frame =
        some (.q6 context.original true context.firstFrame))
      (last : before.index.val+1 = (before.source.moves before.frame.turn).length)
      (gate : context.gate = before.ref) (firstColumn : column.val = 0) (first : index.val = 0) :
      AuthSourceEdge childRef (.outgoing before) (.receiver context (.q6 column index))

/-- A raw skeleton carries only actual physical data, before the joint
sender induction authenticates global word/frame/material registrations.
In particular it does not assume canonical input or a prior prime Commit. -/
structure RawSkeleton {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish) where
  sourceAlias : ∀ child : history.NonseedOccurrence,
    {sourceAlias : PhysicalAlias // aliasTile sourceAlias = (history.placement child).tile}
  parent : ∀ child : history.NonseedOccurrence, history.PositiveParent child

/-- The source value is a declaration with an actual site/full-tile and
choice binding. Its all-birth producer is the joint stage-4 theorem. -/
structure AuthRegistration {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish) (child : history.NonseedOccurrence) where
  source : AuthSource code hcode hseed
  node_eq : source.move = ((history.placement child).position,(history.placement child).tile)
  choice_bound : source.ChoiceBound history child
  root_bound : source.RootBound history child

/-- An actual current SELECT choice slot whose same source row has the
independently defined semantic TAKE annotation. Earlier choice slots and a
terminal E-row do not satisfy this current-row registration. The accepted
row-9 recognition theorem supplies its canonical-input interpretation. -/
def SelectStationRole.IsTake (role : SelectStationRole) : Prop :=
  (((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).slots
      role.trace.row.b role.trace.row.bp).get role.slot).2.2 =
    Tile.Construction.Select.Select.Mode.choice ∧
  Tile.Construction.Select.PrefixEffect.namedTakeB role.trace.row.s role.trace.row.b
    role.trace.row.bp role.trace.row.t = true

/-- A dispatch root retains the actual earlier SELECT TAKE, not merely a
scalar record number or a canonical-looking output word. Its registration
belongs to this same history and this same SELECT input version/frame.
M1/M2 CP35's actual chosen source and M3 §1 clauses 2--3. -/
def SelectedRootBinding {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish}
    (registration : ∀ child : history.NonseedOccurrence, AuthRegistration history child)
    (child : history.NonseedOccurrence)
        (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) : Prop :=
  ∃ (selected terminal : history.NonseedOccurrence) (role : SelectStationRole)
    (final : SelectReturnRole) (lastChoice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
    root.selected = .birth (history.rank selected) ∧ history.Earlier root.selected child ∧
    history.Earlier (.birth (history.rank terminal)) child ∧
    (registration selected).source = .selectStation role (some root.selected) ∧
    (registration terminal).source = .selectReturn final lastChoice ∧
    role.IsTake ∧ role.word = final.word ∧
    role.trace.writtenPrefix ++ [role.trace.row.bp] <+: final.exit.output ∧
    root.word.bits = final.exit.output ∧ final.extra = false ∧
    final.index.val+1 = final.moves.length ∧
    role.word.sender = root.word.sender ∧ role.side = root.side ∧
    role.odd = root.parity ∧ role.frame = root.frame ∧
    final.side = root.side ∧ final.odd = root.parity ∧ final.frame = root.frame

/-- The actual-parent portion of the joint stage-4 authentication result.
Every chosen physical parent is either the literal initialized Q6 gate or
an earlier occurrence linked by the closed native source graph. Cross-owner
parents carry their own earlier finite Commit; universal decoder-root
ownership is deliberately a separate, downstream envelope consequence.
M3 §1 clauses 1--4 and §4.2's actual-predecessor induction. -/
structure AuthenticatedAncestry {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) where
  registration : ∀ child : history.NonseedOccurrence, AuthRegistration history child
  selected_root : ∀ child dispatch,
    (registration child).source = .dispatch dispatch →
    SelectedRootBinding registration child dispatch.source.root
  declared_parent : ∀ child, (registration child).source.DeclaredParent
    (raw.parent child).atom.ref
  source_edge : ∀ child,
    (registration child).source.Initial (raw.parent child).atom.ref
      (.birth (history.rank child)) ∨
    ∃ parent : history.NonseedOccurrence,
      (raw.parent child).atom.ref = .birth (history.rank parent) ∧
      AuthSourceEdge (.birth (history.rank child))
        (registration parent).source (registration child).source
  represented_parent : ∀ child parent : history.NonseedOccurrence,
    (raw.parent child).atom.ref = .birth (history.rank parent) →
    ParentDecoration history child (registration parent).source.owner
      (registration child).source.owner

/-- M3 §1 clause 5 quantifies over every exact decoder witness and every
noninitial occurrence used by it. No preferred SELECT trace or selected
witness may replace this universal root condition. It is produced downstream
from actual-prefix envelopes, after the joint sender authentication. -/
def DecoderRootOwnership {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source)
    (registration : ∀ child : history.NonseedOccurrence, AuthRegistration history child) : Prop :=
  ∀ (block : Position 2) (targetTile : TileType 2 (GluePort code.Label))
    (witness : ExactDecoderWitness code hcode hseed source block targetTile),
    witness.NativeSeed ∧ ∀ child : history.NonseedOccurrence,
      witness.UsesOccurrence history child → (registration child).source.owner = block

namespace SourceTransport

open Tile.Construction.Passes.Out.OutgoingSource

/-- Rescheduling changes only actual occurrence references. Native words,
controls, affine frames and finite source indices remain the same data. -/
def delayRun (f : Nat → Nat) (run : DelayRun) : DelayRun :=
  { run with original := run.original.reindex f }

def outExit (f : Nat → Nat) {word : WordVersion} {side : Fin 4} {odd : Bool}
    (exit : OutExit word side odd) : OutExit (word.reindex f) side odd :=
  ⟨exit.column,exit.final,exit.trace,exit.live⟩

def cbpExit (f : Nat → Nat) {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) :
    Dispatch.CbpExit (word.reindex f) side odd start :=
  ⟨exit.column,exit.final,exit.trace,exit.key,exit.live⟩

/-- Complete outgoing source metadata, with every rooted version anchor
transported and no change of a pre-existing source control or physical frame. -/
def outgoingPiece (f : Nat → Nat) : SourcePiece → SourcePiece
  | .outStation w d p c trace => .outStation (w.reindex f) d p c trace
  | .outExtra w d p exit => .outExtra (w.reindex f) d p (outExit f exit)
  | .bterm w d p exit => .bterm (w.reindex f) d p (outExit f exit)
  | .lift1 w p key live => .lift1 (w.reindex f) p key live
  | .copy w p pass mode => .copy (w.reindex f) p pass mode
  | .travelStation w p mode c => .travelStation (w.reindex f) p mode c
  | .travelRoute w p mode key live => .travelRoute (w.reindex f) p mode key live
  | .delayStation run c => .delayStation (delayRun f run) c
  | .delayIdle run phase key => .delayIdle (delayRun f run) phase key
  | .delayNew run deposit => .delayNew (delayRun f run) deposit
  | .delayTail run deposit continuing => .delayTail (delayRun f run) deposit continuing
  | .tdmStation w pass mode p c => .tdmStation (w.reindex f) pass mode p c
  | .tdmRoute w pass mode p => .tdmRoute (w.reindex f) pass mode p
  | .tdnStation w pass p c => .tdnStation (w.reindex f) pass p c
  | .tdnRoute w pass p => .tdnRoute (w.reindex f) pass p

def dispatchRoot (f : Nat → Nat) (root : Dispatch.Root) : Dispatch.Root :=
  { root with selected := root.selected.reindex f, word := root.word.reindex f }

def dispatchPiece (f : Nat → Nat) : Dispatch.SourcePiece → Dispatch.SourcePiece
  | .cbpStation root phase c trace => .cbpStation (dispatchRoot f root) phase c trace
  | .cbpExtra root phase exit key =>
      .cbpExtra (dispatchRoot f root) phase (cbpExit f exit) key
  | .cbpReturn root phase exit key =>
      .cbpReturn (dispatchRoot f root) phase (cbpExit f exit) key
  | .fupStation root pass c => .fupStation (dispatchRoot f root) pass c
  | .fupPrefix root pass => .fupPrefix (dispatchRoot f root) pass
  | .fupSegment root pass segment => .fupSegment (dispatchRoot f root) pass segment
  | .fupHead root pass => .fupHead (dispatchRoot f root) pass
  | .fanStation root c => .fanStation (dispatchRoot f root) c
  | .fanReset root live => .fanReset (dispatchRoot f root) live
  | .fanHead root live => .fanHead (dispatchRoot f root) live
  | .fanGate root live bay => .fanGate (dispatchRoot f root) live bay

/-- PRE transport admits a different prospective OUT row only while the
actual choice remains unbound and every already seen whole source atom is
identical. This is metadata refinement at the SAME occurrence index. -/
def PendingOutgoing (f : Nat → Nat) (before after : Occurrence) : Prop :=
  match before.source,after.source with
  | .outStation w d p c old,.outStation w' d' p' c' next =>
      w' = w.reindex f ∧ d' = d ∧ p' = p ∧ c'.val = c.val ∧
      old.state = next.state ∧ old.writtenPrefix = next.writtenPrefix ∧
      before.choice = none ∧ after.choice = none ∧
      (before.source.moves before.frame.turn).take (before.index.val+1) =
        (after.source.moves after.frame.turn).take (after.index.val+1)
  | _,_ => False

def Outgoing (f : Nat → Nat) (before after : Occurrence) : Prop :=
  after.ref = before.ref.reindex f ∧ after.parent = before.parent.reindex f ∧
  after.frame = before.frame ∧ after.index.val = before.index.val ∧
  ((after.source = outgoingPiece f before.source ∧
      after.choice = before.choice.map (EntryRef.reindex f)) ∨
    PendingOutgoing f before after)

/-- The corresponding PRE refinement for AL/PA CBP source stations. A
post-choice record instead keeps its complete reindexed source row/ref. -/
def PendingDispatch (f : Nat → Nat) (before after : Dispatch.Occurrence) : Prop :=
  match before.source,after.source with
  | .cbpStation root phase c old,.cbpStation root' phase' c' next =>
      root' = dispatchRoot f root ∧ phase'.val = phase.val ∧ c'.val = c.val ∧
      old.state = next.state ∧ old.writtenPrefix = next.writtenPrefix ∧
      before.choice = none ∧ after.choice = none ∧
      before.source.moves.take (before.index.val+1) =
        after.source.moves.take (after.index.val+1)
  | _,_ => False

def Dispatching (f : Nat → Nat) (before after : Dispatch.Occurrence) : Prop :=
  after.ref = before.ref.reindex f ∧ after.parent = before.parent.reindex f ∧
  after.index.val = before.index.val ∧
  ((after.source = dispatchPiece f before.source ∧
      after.choice = before.choice.map (EntryRef.reindex f)) ∨
    PendingDispatch f before after)

/-- Receiver data retain the same anchored source job under rank
transport. The native delivered fields and affine source parameters stay fixed. -/
def receiverContext (f : Nat → Nat) {code : CanonicalTargetCode 2}
    (context : ReceiverContext code) : ReceiverContext code :=
  { context with
    original := context.original.reindex f
    gate := context.gate.reindex f
    head := context.head.reindex f }

/-- Constructor and source indices distinguish roles without inspecting
any stock, state catalog or future continuation. -/
def receiverIndex {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {context : ReceiverContext code} :
    ReceiverRole hcode hseed context → Nat × Nat × Nat
  | .q6 c i => (0,c.val,i.val)
  | .chain i => (1,0,i.val)
  | .probe row i => (2,row.val,i.val)
  | .reset row i => (3,row.val,i.val)
  | .apex i => (4,0,i.val)
  | .claim => (5,0,0)
  | .ret i => (6,0,i.val)
  | .cd i => (7,0,i.val)

def Selecting (f : Nat → Nat) (before after : SelectStationRole)
    (oldChoice newChoice : Option EntryRef) : Prop :=
  after.word = before.word.reindex f ∧ after.side = before.side ∧ after.odd = before.odd ∧
  after.frame = before.frame ∧ after.column.val = before.column.val ∧
  after.slot.val = before.slot.val ∧ after.trace.state = before.trace.state ∧
  after.trace.writtenPrefix = before.trace.writtenPrefix ∧
  match oldChoice with
  | none => newChoice = none ∧ before.sourcePrefix = after.sourcePrefix
  | some ref => newChoice = some (ref.reindex f) ∧ after.trace.row = before.trace.row

def Returning (f : Nat → Nat) (before after : SelectReturnRole) : Prop :=
  after.word = before.word.reindex f ∧ after.side = before.side ∧ after.odd = before.odd ∧
  after.frame = before.frame ∧ after.extra = before.extra ∧ after.index.val = before.index.val ∧
  after.exit.column.val = before.exit.column.val ∧ after.exit.key = before.exit.key ∧
  after.exit.trace.state = before.exit.trace.state ∧
  after.exit.trace.writtenPrefix = before.exit.trace.writtenPrefix ∧
  after.exit.trace.row = before.exit.trace.row

/-- The fixed metadata-preservation relation for the authenticated sum.
Only unbound CBP presentations may refine; actual words, seen atoms,
control/prefix data and every bound choice are preserved under rank transport. -/
def Source (f : Nat → Nat) {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} :
    AuthSource code hcode hseed → AuthSource code hcode hseed → Prop
  | .receiver context role,.receiver nextContext nextRole =>
      nextContext = receiverContext f context ∧ receiverIndex nextRole = receiverIndex role
  | .selectStation before choice,.selectStation after nextChoice =>
      Selecting f before after choice nextChoice
  | .selectReturn before choice,.selectReturn after nextChoice =>
      Returning f before after ∧ nextChoice = choice.reindex f
  | .dispatch before,.dispatch after => Dispatching f before after
  | .outgoing before,.outgoing after => Outgoing f before after
  | _,_ => False

end SourceTransport

end

end Tile.Construction.Prefix.Source


