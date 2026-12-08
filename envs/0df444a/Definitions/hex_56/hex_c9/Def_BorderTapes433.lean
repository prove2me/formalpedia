-- Prove2me | Definitions.hex_56.hex_c9.Def_BorderTapes433
-- name    : BorderTapes433
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T16:56:59.292143+00:00
-- url     : https://prove2.me/theorems/56c9f481-c10f-52bc-9bce-274a16564125
-- title:
--   Bounded team tapes and consistency checks for signed processor rows
-- statement:
--   This module specifies the input tape, encoded fragments, event streams, site geometry, and consistency checks needed for replaying the signed processor. Adapted from OpenAI under Apache 2.0 to Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/TransmissionSiteAdvice.lean

import Mathlib

import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
-- OAI.Computability.VPVNP.RAMTapeISAPrepare
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM TapeWord

variable {v w p r k : ℕ}

/-- Compile the deterministic portion of an instruction, staging operands and leaving a
comparison bit for a conditional jump. -/
def prepare : Instr v p r k → FiniteRoutine (Port r k)
  | .constant dst val _ => loadLiteral val.val dst
  | .publicWord dst j _ => loadOperand (.pub j) (.reg dst)
  | .stateWord dst _ => loadOperand .persistent (.reg dst)
  | .copy dst src _ => if src = dst then FiniteRoutine.ret else loadOperand (.reg src) (.reg dst)
  | .binary op dst x y _ => binary op dst x y
  | .loadPrivate dst addr _ => loadPrivate dst addr
  | .storePrivate addr src _ => storePrivate addr src
  | .jumpEq x y _ _ => compareRegs .eq x y
  | .jumpLt x y _ _ => compareRegs .lt x y
  | _ => FiniteRoutine.ret

/-- Bank after the instruction’s local effects, with its jump-test bit placed on work stack
zero when applicable. -/
def preparedBank (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) : Stacks (Port r k) :=
  let s := configBank pub (post i pub c)
  match jumpTest i c with
  | none => s
  | some b => Function.update s (.work 0) [b]

/-- The dispatch bound is independent of register values, addresses, and
private branch choices. Each private load may inspect every prior write. -/
def prepareBound (width writes : ℕ) := 100 * (width + 1)^2 * (writes + 1)

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstProbeStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbeStep

open VPVNP RAMTape BurstRAM RAMSerialization TeamProbeEmit

variable {w H : ℕ}

/-- The emitter's registers, the reversed private string, and the caller's loop ports. -/
inductive Port where
  | probe (p : TeamProbeEmit.Port)
  | privateReverse | privateInput | marks | width | saved
  deriving DecidableEq, Fintype

/-- A logical operand in the shared probe emitter. -/
abbrev word (i : Operand) : Port := .probe (.operand i)

def operands (a tick old : Word w) : Operand → Word w
  | .address => a
  | .tick => tick
  | .before | .after => old

/-- The two widened sorting slots for a read-only burst probe. -/
def pair (a tick old : Word w) : List (WordRecord (w+1)) :=
  let z := operands a tick old
  TeamTapeSorting.wordPair (widenRecord (TeamProbeEmit.probe z)) (probeFits z)

/-- At a burst-word boundary the next guess starts on a blank previous-word stack. -/
structure Ready (hw : 2 ≤ w+1) (H : ℕ) (a tick : Word w)
    (rs : List (WordRecord (w+1))) (rev : List Bool) (s : Stacks Port) : Prop where
  /-- Address of the next consecutive word. -/
  address : s (word .address) = BurstRAM.wordBits a
  /-- Logical time of this probe. -/
  time : s (word .tick) = BurstRAM.wordBits tick
  /-- Destination for the next word guess. -/
  before : s (word .before) = []
  /-- The read-only probe's result word will be staged here. -/
  after : s (word .after) = []
  /-- Words read so far, accumulated in reverse bit order. -/
  bytes : s .privateReverse = rev
  /-- Empty temporary stack for copying and incrementing words. -/
  scratch : s (.probe .temp) = []
  /-- Reusable widened registers contain at most one widened word. -/
  lifted : ∀ k, (s (.probe (.lifted k))).length ≤ w+1
  /-- The physical sorter already contains precisely the specified prefix. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.probe ∘ TeamProbeEmit.Port.buffer)
  /-- Reusable serialization registers fit the sorting width. -/
  fields : ∀ j, (s (.probe (.buffer (.field j)))).length ≤ w+1

abbrev tmp : Port := .probe .temp

def finish : FiniteRoutine Port :=
  ((EvaluatorRadixDivision.reverseOnto (word .before) .privateReverse).followedBy
    (SliceArithmetic.CallClear.clear (word .after))).followedBy
    ((increment (word .address) tmp).followedBy (increment (word .tick) tmp))

/-- The deterministic portion of one burst iteration, immediately after the word guess. -/
def program : FiniteRoutine Port :=
  ((TeamWords.assign (word .before) (word .after) tmp).followedBy
    (TeamProbeEmit.program.onPorts Port.probe)).followedBy finish

end TeamBurstProbeStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstProbeControl
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP RAMTape BurstRAM
open TeamBurstProbeStep (Port Ready next pair word)

/-- Emit the accumulated words in chronological order on the private input stack. -/
def finish : FiniteRoutine Port := EvaluatorRadixDivision.reverseOnto .privateReverse .privateInput

/-- Fixed states of the variable-length probe loop. -/
inductive LoopState
  | test
  | guess (q : TeamGuessWord.State)
  | emit (q : TeamBurstProbeStep.program.State)
  | finish (q : finish.State)
  deriving Fintype

noncomputable instance : DecidableEq LoopState := Classical.decEq _

/-- The guessing routine writes directly to the read's previous-word register. -/
def guessPorts : TeamGuessWord.Port → Port
  | .width => .width
  | .saved => .saved
  | .out => word .before

/-- The terminal guess state is the entry to the physical deterministic emission. -/
def guessLabel {R : Type*} (label : LoopState → R) : TeamGuessWord.State → R
  | .done => label (.emit TeamBurstProbeStep.program.body.entry)
  | q => label (.guess q)

/-- Embed the entire loop directly into the outer validator. The empty counter goes to
the private-input reversal; the two choices in each old-word bit remain distinct. -/
def rows {K R : Type} (ports : Port → K) (label : LoopState → R) (resume : R) :
    LoopState → StackOp K R
  | .test => .pop (ports .marks) fun b => b.elim (label (.finish finish.body.entry))
      (fun _ => guessLabel label .scan)
  | .guess q => (TeamGuessWord.code q).rename (ports ∘ guessPorts) (guessLabel label)
  | .emit q => (TeamBurstProbeStep.program.body.code q).rename ports (Option.elim · (label .test) (label ∘ LoopState.emit))
  | .finish q => (finish.body.code q).rename ports (Option.elim · resume (label ∘ LoopState.finish))

variable {K R : Type}

variable [DecidableEq K]

/-- Stack updates when a complete private argument is installed. -/
def finalized (s : Stacks Port) (rev : List Bool) : Stacks Port :=
  Function.update (Function.update s .privateReverse []) .privateInput rev.reverse

/-- Probe pairs emitted on a fixed chronological list of old-word choices. -/
def records {w : ℕ} (a tick : Word w) : List (Word w) → List (RAMSerialization.WordRecord (w+1))
  | [] => []
  | old :: xs => pair a tick old ++ records (next a) (next tick) xs

/-- Private byte stream in low-bit-first word order. -/
def bytes {w : ℕ} (vs : List (Word w)) : List Bool := vs.flatMap BurstRAM.wordBits

/-- Iterated modulo-word address or time counter. -/
def advance {w : ℕ} (k : ℕ) (a : Word w) : Word w :=
  Nat.rec a (fun _ b => next b) k

/-- A loop-ready bank, with an empty private input until the final reversal. -/
structure LoopReady {w : ℕ} (hw : 2 ≤ w+1) (H : ℕ) (a tick : Word w)
    (rs : List (RAMSerialization.WordRecord (w+1))) (rev : List Bool) (q : ℕ) (s : Stacks Port) : Prop where
  step : Ready hw H a tick rs rev s
  marks : s .marks = List.replicate q true
  width : s .width = List.replicate w true
  saved : s .saved = []
  input : s .privateInput = []

variable {w H q : ℕ} {hw : 2 ≤ w+1} {a tick : Word w}
    {rs : List (RAMSerialization.WordRecord (w+1))} {rev : List Bool} {s : Stacks Port}

/-- The deterministic removal of a length mark leaves the entire probe bank intact. -/
def afterPop (s : Stacks Port) (q : ℕ) : Stacks Port := Function.update s .marks (List.replicate q true)

end TeamBurstProbe

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortOneStagePorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMBoundary Boundary

/-- The extra port holds the unary number of records in a site block. -/
abbrev Port := SortLayerRows.Port ⊕ Unit

def row (p : SortRow.Port) : Port := .inl (.inl (.inl p))

/-- Initialize one stage's row and boundary stacks, including the site identifier, stage
exponents, live record streams, flags and unary block size. -/
def bank {d : ℕ} (v : Word d) (a j w h : ℕ) (current next send recv flags : List Bool) :
    Stacks Port :=
  Sum.elim (SortOffsets.idle (SortLayerRows.bank v a j w current next send recv flags) h)
    (fun _ => List.replicate (2^h) true)

/-- Connect the local-versus-cross-site stride test to the row-width and stride counters and
temporary storage. -/
def dispatchPorts : SortLayerDispatch.Port → Port
  | .width => .inl (.inr .width)
  | .stride => .inl (.inl (.inr .stride))
  | .tmp => .inl (.inl (.inr .tmp))

/-- Route block splitting and advancement to the same current, next, incident and scratch
stacks used by the row traversal. -/
def boundaryPorts : SortBoundary.Port → Port
  | .current => row .current
  | .next => row .next
  | .crossSend => row .crossSend
  | .crossReceive => row .crossReceive
  | .width => row .width
  | .slots => .inr ()
  | .scratch1 => row .lookup
  | .scratch2 => row .saved

/-- The local branch leaves the incident stream in place. The cross-site
branch separates its first block onto the send stack. -/
def prepare : FiniteRoutine Port :=
  SortLayerDispatch.routine dispatchPorts (SortBoundary.splitCross.onPorts boundaryPorts) .ret

/-- Discard the old current block and reverse the completed next block into its place on the
stage's physical ports. -/
def advance : FiniteRoutine Port := SortBoundary.advance.onPorts boundaryPorts

/-- Share the stage's phase and stride directly with the schedule counters and route its
remaining stacks to the schedule's data bank. -/
def schedulePorts : Port → SortSchedule.Port Port
  | .inl (.inl (.inr .phase)) => .inl .phase
  | .inl (.inl (.inr .stride)) => .inl .stride
  | p => .inr p

/-- Between layers, the schedule itself supplies phase and stride. -/
def data {d : ℕ} (v : Word d) (w h : ℕ) (cur : Word h → RawSlot w)
    (recv flags : List Bool) : Stacks Port :=
  bank v 0 0 w h (blockBytes (List.ofFn cur)) [] [] recv flags

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortLayerRowsModel
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

/-- Right comparator operand at a row, obtained from the partner in the local block for a local
stride and from the received row for a cross-site stride. -/
def other (s : Stage (h+d)) (current recv : Wires h (RawSlot w)) (i : Word h) : RawSlot w :=
  if s.stride < h then current (peerIndex s i) else recv i

/-- Output record at this row after comparing it with its partner and applying the stage's
minimum-or-maximum orientation. -/
def selected (s : Stage (h+d)) (v : Word d) (current recv : Wires h (RawSlot w))
    (i : Word h) : RawSlot w :=
  SortRow.chosen (keepMin s v i) (current i) (other s current recv i)

/-- Per-row validity bits checking both operands' formats and, on a cross-site stride, equality
of the sent record with the current row. -/
def checks (s : Stage (h+d)) (current send recv : Wires h (RawSlot w)) (i : Word h) : List Bool :=
  SortRow.selectOK (current i) (other s current recv i) ::
    (if s.stride < h then [] else [SortRow.verifyOK (current i) (send i)])

/-- The pending suffix for a given direction. On a local stride the following
fields have not been consumed. -/
def pending (s : Stage (h+d)) (field : Wires h (RawSlot w)) (tail : List Bool) (k : ℕ) : List Bool :=
  if s.stride < h then tail else blockBytes ((List.ofFn field).drop k) ++ tail

/-- Bits of the first k chosen records in reverse order prepended to the existing next-block
stack. -/
def pushed (f : Wires h (RawSlot w)) (next : List Bool) (k : ℕ) : List Bool :=
  (blockBytes ((List.ofFn f).take k)).reverse ++ next

/-- Flags for the first k completed rows, stacked in reverse row order ahead of earlier flags. -/
def latched (f : Word h → List Bool) (flags : List Bool) (k : ℕ) : List Bool :=
  ((List.ofFn f).take k).reverse.flatten ++ flags

/-- Ambient state between callbacks, with all address and record scratch free. -/
def prefixBank (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) (k : ℕ) : Stacks Data :=
  bank v s.phase s.stride w (blockBytes (List.ofFn current)) (pushed (selected s v current recv) next k)
    (pending s send sendTail k) (pending s recv recvTail k) (latched (checks s current send recv) flags k)

/-- The incident stream at layer entry, beginning with the stage's record block exactly when
the stride crosses sites. -/
def fieldsBefore (s : Stage (h+d)) (field : Wires h (RawSlot w)) (tail : List Bool) :=
  if s.stride < h then tail else blockBytes (List.ofFn field) ++ tail

/-- The counter pass and the two physical record lookups per row have a quadratic
bound in the local row count, with linear dependence on the two widths. -/
def budget (h d w a j : ℕ) : ℕ :=
  6*h+7 + 2^h*(SortRowAddress.budget h d a j + 4096*(2^h+1)*(w+1) + 4*h+6)

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowProgram
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

/-- Run the row comparator on the chosen right operand and retain the minimum or maximum as
directed. -/
def select (src : RightSource) (keepMin : Bool) : FiniteRoutine Port :=
  (Sorter.select keepMin).onPorts (comparePorts src)

/-- Compare the staged local record with the outgoing record and emit the verification flag. -/
def verify : FiniteRoutine Port := Sorter.verify.onPorts (comparePorts .outgoing)

/-- Pop the public comparator orientation and consume the two staged
records. A missing address decision rejects. -/
def oriented (src : RightSource) : FiniteRoutine Port :=
  .ofRoutine (Routine.popCase Port.orientation (Routine.halt false) (select src false).body
    (select src true).body)

/-- Fetch the current row and its local partner, then apply the comparison in the requested
orientation. -/
def localPass : FiniteRoutine Port :=
  (fetch .first).followedBy ((fetch .other).followedBy (oriented .localRegister))

/-- Verify the outgoing copy against the current row, fetch that row again, and compare it with
the incoming partner. -/
def crossPass : FiniteRoutine Port :=
  (fetch .first).followedBy (verify.followedBy ((fetch .first).followedBy (oriented .incoming)))

def branch : FiniteRoutine Port :=
  .ofRoutine (Routine.popCase Port.localFlag (Routine.halt false) crossPass.body localPass.body)

/-- Dispatch on the local-stride flag, execute the corresponding row pass, and clear the
partner offset. -/
def program : FiniteRoutine Port := branch.followedBy clearPartner

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortLayerRowsProgram
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

/-- Compute the partner and comparison direction from the row address, then execute the record
routine on that row. -/
def row : FiniteRoutine Port :=
  (SortRowAddress.routine.onPorts addressPorts).followedBy (SortRow.program.onPorts rowPorts)

/-- Use the finite row iterator to execute the address and record routines at every row in the
layer. -/
def program : FiniteRoutine Port := SortOffsets.routine row

variable {h d w : ℕ} (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
  (next sendTail recvTail flags : List Bool)

/-- The physical record subroutine consumes the two field heads precisely on
a nonlocal stride. The next unread message offsets are the suffixes at `i+1`. -/
def recordVisit (i : Word h) : Prop :=
  let data := prefixBank s v current send recv next sendTail recvTail flags i.val
  let rs := prepared s v i data ∘ rowPorts
  ∃ t ≤ 4096*(2^h+1)*(w+1), SortRow.program.Runs t rs
    (SortRow.result rs (keepMin s v i) (current i) (other s current recv i)
      (if s.stride < h then none else some (send i))
      (pending s send sendTail (i.val+1)) (pending s recv recvTail (i.val+1)))

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowCompare
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

/-- The comparator starts with w unary width markers and empty width scratch, saved operand
buffers and selection staging. -/
structure CompareReady (w : ℕ) (s : Stacks Port) : Prop where
  width : s .width = List.replicate w true
  widthBack : s .widthBack = []
  savedLeft : s .savedLeft = []
  savedRight : s .savedRight = []
  selectTmp : s .selectTmp = []

/-- The caller retains the unread part of both operands. -/
def compareResult (s : Stacks Port) (src : RightSource) (lt rt chunk : List Bool) (flag : Bool) :
    Stacks Port := fun p =>
  if p = .left then lt else if p = src.port then rt else if p = .next then chunk ++ s .next else
    if p = .flags then flag :: s .flags else s p

def bank (s : Stacks Port) (lt rt : List Bool) : Sorter.Bank :=
  ⟨lt, rt, [], [], [], [], [], s .next, s .flags⟩

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortReplayLayer
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMMemory RAMSort RAMBoundary SortLayerRows

variable {h d w : ℕ}

/-- The current block of raw five-word rows and the accumulated Boolean validity flags of the
physical replay. -/
abbrev State (h w : ℕ) := Wires h (RawSlot w) × List Bool

/-- Replay one bitonic stage using its incident send and receive fields, replacing the local
block by the selected rows and accumulating their checks. -/
def update (raw : ℕ → Bool) (v : Word d) (x : State h w) (s : Stage (h+d)) : State h w :=
  let send := fieldWords w raw s 0
  let recv := fieldWords w raw s 1
  (selected s v x.1 recv, (List.ofFn (SortLayerRows.checks s x.1 send recv)).reverse.flatten ++ x.2)

/-- Parse every raw five-word row in a physical block to the ordered slot used in the checked
sorting replay. -/
abbrev decoded (hw : 2 ≤ w) (x : Wires h (RawSlot w)) : Wires h (OrderedSlot (Word w)) :=
  fun i => parsedSlot hw (x i)

/-- Each raw row of this block is exactly the canonical encoding of its parsed slot. -/
abbrev CanonicalBlock (hw : 2 ≤ w) (x : Wires h (RawSlot w)) := ∀ i, Canonical hw (x i)

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeHandoffCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM TapeWord

/-- Local refusal hands off the unchanged state. Global overrun rejects. -/
inductive Decision where
  | handoff | reject | execute
  deriving DecidableEq

instance : Fintype Decision := derive_fintype% _

/-- Classification with the paper's strict post-instruction overflow rule. -/
def decision (remaining global burst : ℕ) : Decision :=
  if remaining ≤ burst then .handoff else if global ≤ burst then .reject else .execute

/-- A greedy handoff occurs exactly when the next instruction would exceed this processor's block. -/
theorem decision_handoff_iff (remaining global burst : ℕ) :
    decision remaining global burst = .handoff ↔ remaining < 1 + burst := by
  unfold decision
  split_ifs <;> simp_all <;> omega

/-- Scratch and read-only operands for the two fixed binary comparison scans. -/
inductive GuardPort where
  | remaining | global | burst | tmp | out
  deriving DecidableEq

instance : Fintype GuardPort := derive_fintype% _

/-- Switch to the global comparison only when the instruction fits locally. -/
inductive GuardState where
  | scan (global : Bool) (q : SuccessorCap.State)
  | done (d : Decision)
  deriving Fintype

def guardPorts (global : Bool) : ScanPort → GuardPort
  | .left => if global then .global else .remaining
  | .right => .burst
  | .tmp => .tmp
  | .out => .out

def guardLabel (global : Bool) : SuccessorCap.State → GuardState
  | .done noSpace => if global then .done (if noSpace then .reject else .execute)
    else if noSpace then .done .handoff else .scan true (.left true)
  | q => .scan global q

/-- A single finite table, independent of word width. The comparison loops restore every operand. -/
def guardCode : StackCode GuardPort GuardState
  | .scan b q => (SuccessorCap.code q).rename (guardPorts b) (guardLabel b)
  | .done d => .halt (d != .reject)

/-- Layout of the charged counts on the three read-only input ports. -/
def guardBank {w : ℕ} (remaining global burst : Word w) : Stacks GuardPort
  | .remaining => wordBits remaining
  | .global => wordBits global
  | .burst => wordBits burst
  | .tmp | .out => []

open RAMTape.PublicExprMachine

/-- Physical register file for a clock update. Slots zero and one hold remaining local and
global ticks, slot two holds elapsed global ticks, slots three and four are the burst length
and one, and slot five receives the charge. -/
def chargeRegisters {w : ℕ} (l g elapsed q : Word w) : Fin 6 → Word w := ![l,g,elapsed,q,1,0]

/-- Four physical word operations, with an exact unit increment even when the burst is empty. -/
def chargeCode : FiniteRoutine (ISA.Port 6 0) :=
  (((Arithmetic.add.code 5 3 4).followedBy (Arithmetic.sub.code 0 0 5)).followedBy
    (Arithmetic.sub.code 1 1 5)).followedBy (Arithmetic.add.code 2 2 5)

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeHandoffStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine

/-- The pre-instruction code has separate guard, clock-update and terminal phases. -/
inductive StepState where
  | guard (q : GuardState)
  | charge (q : chargeCode.State)
  | done (d : Decision)
  deriving Fintype

def stepPorts : GuardPort → ISA.Port 6 0
  | .remaining => .reg 0
  | .global => .reg 1
  | .burst => .reg 3
  | .tmp => .work 0
  | .out => .work 1

def dispatch : GuardState → StepState
  | .done .execute => .charge chargeCode.body.entry
  | .done d => .done d
  | q => .guard q

/-- Branch to the charged instruction, unchanged handoff, or rejected clock overrun.
The row table depends only on the fixed layout and is independent of word width. -/
def stepCode : StackCode (ISA.Port 6 0) StepState
  | .guard q => (guardCode q).rename stepPorts dispatch
  | .charge q => (chargeCode.body.code q).rename id (fun next => next.elim (.done .execute) StepState.charge)
  | .done d => .halt (d != .reject)

/-- The six physical counter words on returning from a successful charge. -/
def chargedRegisters {w : ℕ} (l g elapsed q : Word w) : Fin 6 → Word w :=
  ![packed w (l.val-(1+q.val)), packed w (g.val-(1+q.val)), packed w (elapsed.val+(1+q.val)),
    q, (1 : Word w), packed w (1+q.val)]

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeHandoffStartup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM TapeWord RAMTape.PublicExprMachine

/-- Startup register bank. The limit in slot one will be replaced by the available
global countdown; slots zero and two already hold the new full block and incoming time. -/
def startupRegisters {w : ℕ} (H limit elapsed q : Word w) : Fin 6 → Word w :=
  chargeRegisters H limit elapsed q

def startupPorts : ScanPort → ISA.Port 6 0
  | .left => .reg 2
  | .right => .reg 1
  | .tmp => .work 0
  | .out => .work 1

abbrev subtractElapsed : FiniteRoutine (ISA.Port 6 0) := Arithmetic.sub.code 1 1 2

/-- Read the clock comparison and prepare the global countdown only on a valid incoming time. -/
inductive StartupState where
  | scan (q : SuccessorCap.State)
  | subtract (q : subtractElapsed.State)
  | done (ok : Bool)
  deriving Fintype

def startupDispatch : SuccessorCap.State → StartupState
  | .done valid => if valid then .subtract subtractElapsed.body.entry else .done false
  | q => .scan q

/-- Finite startup controller shared by all word widths and all processor numbers. -/
def startupCode : StackCode (ISA.Port 6 0) StartupState
  | .scan q => (SuccessorCap.code q).rename startupPorts startupDispatch
  | .subtract q => (subtractElapsed.body.code q).rename id
      (fun next => next.elim (.done true) StartupState.subtract)
  | .done ok => .halt ok

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeHandoff
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP BurstRAM Filter

/-- Register state kept across RAM instructions. Private subroutine tapes and signs
belong to the computation inside a block. -/
structure Control (w k : ℕ) where
  /-- Program counter word. -/
  pc : Word w
  /-- The fixed number of live register words. -/
  regs : Fin k → Word w

variable {w k : ℕ}

/-- Close the live instruction fields as soon as the program accepts. -/
def capture (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k) (tick : Word w) :
    Frame w k :=
  match P s with
  | .accept => .accepted tick
  | _ => .live s.pc s.regs tick

/-- Deterministic register replay on the proposed instruction choices and retrieved old words. -/
def advance (P : Control w k → TeamRAM.Instr w (Control w k)) :
    Control w k → List (TeamRAM.Event w) → Option (Control w k)
  | s, [] => some s
  | s, e :: es => match (P s).advance e.choices e.old with
    | none => none
    | some (next, _) => advance P next es

theorem advance_prefix (P : Control w k → TeamRAM.Instr w (Control w k))
    (s : Control w k) (front tail : List (TeamRAM.Event w)) (hl : TeamRAM.Local P s (front ++ tail)) :
    ∃ s', advance P s front = some s' ∧ TeamRAM.Local P s' tail := by
  induction front generalizing s with
  | nil => exact ⟨s, rfl, hl⟩
  | cons e es ih =>
    obtain ⟨_, next, hnext, hlocal⟩ := hl
    obtain ⟨s', hs, hl'⟩ := ih next hlocal
    exact ⟨s', by simpa [advance, hnext] using hs, hl'⟩

/-- Charge of a chunk of actual adaptive RAM events. -/
abbrev cost (es : List (TeamRAM.Event w)) : ℕ := RAMBuckets.cost (fun e => e.action.extra) es

/-- Local register replay from an incoming shared frame. A halted frame propagates only
across an empty chunk. A live frame accumulates the entire chunk's charge, checking the
global cap before storing the resulting tick word. -/
def nextFrame (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w) :
    Frame w k → List (TeamRAM.Event w) → Option (Frame w k)
  | .accepted t, es => if es.isEmpty && decide (t ≤ limit) then some (.accepted t) else none
  | .live pc regs t, es =>
    if t.val + cost es ≤ limit.val then (advance P ⟨pc, regs⟩ es).map
      (fun s' => capture P s' (RAMTape.PublicExprMachine.packed w (t.val + cost es))) else none

/-- A legal incoming state is either the native live register state or its canonical
accepted encoding when the native control is already at its terminal. -/
def Incoming (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k) (tick : Word w)
    (f : Frame w k) : Prop :=
  f = .live s.pc s.regs tick ∨ (P s = .accept ∧ f = .accepted tick)

theorem incoming_capture (P : Control w k → TeamRAM.Instr w (Control w k))
    (s : Control w k) (t : Word w) : Incoming P s t (capture P s t) := by
  cases h : P s <;> simp [Incoming, capture, h]

/-- Validating a chunk recovers the native successor state, its cumulative tick and
a locally valid residual path. In the halted case the residual path must already be empty. -/
theorem nextFrame_spec (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k)
    (t limit : Word w) (f : Frame w k) (hf : Incoming P s t f)
    (front tail : List (TeamRAM.Event w)) (hl : TeamRAM.Local P s (front ++ tail))
    (hc : t.val + cost front ≤ limit.val) :
    ∃ s', TeamRAM.Local P s' tail ∧ nextFrame P limit f front =
      some (capture P s' (RAMTape.PublicExprMachine.packed w (t.val + cost front))) := by
  rcases hf with rfl | ⟨ha, rfl⟩
  · obtain ⟨s', he, hl'⟩ := advance_prefix P s front tail hl
    exact ⟨s', hl', by simp [nextFrame, hc, he]⟩
  · cases front with
    | nil =>
      have htime : t ≤ limit := by simpa [cost, RAMBuckets.cost] using hc
      exact ⟨s, hl, by simp [nextFrame, htime, capture, ha, cost, RAMBuckets.cost]⟩
    | cons e rest =>
      have hx := hl.1
      simp [ha, TeamRAM.Instr.action] at hx

/-- The full list of outgoing processor frames, including the last processor's terminal.
At an internal boundary the compared outgoing raw bits are exactly the successor's inputs. -/
def Chain (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w) :
    Frame w k → List (List (TeamRAM.Event w)) → List (Frame w k) → Prop
  | _, [], fs => fs = []
  | _, _ :: _, [] => False
  | f, block :: blocks, f' :: fs => nextFrame P limit f block = some f' ∧ Chain P limit f' blocks fs

/-- The local boundary tests force every handoff frame, including in singleton teams. -/
theorem chain_unique (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    {f : Frame w k} {blocks : List (List (TeamRAM.Event w))} {fs gs : List (Frame w k)}
    (hf : Chain P limit f blocks fs) (hg : Chain P limit f blocks gs) : fs = gs := by
  induction blocks generalizing f fs gs with
  | nil => exact hf.trans hg.symm
  | cons b bs ih =>
    cases fs with
    | nil => exact hf.elim
    | cons x xs =>
      cases gs with
      | nil => exact hg.elim
      | cons y ys =>
        obtain rfl := Option.some.inj (hf.1.symm.trans hg.1)
        exact congrArg (_ :: ·) (ih hf.2 hg.2)

/-- All processor boundaries can be filled, and the last processor finishes with a
canonical accepted halt at the cumulative charge of the full path. -/
theorem exists_chain (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k)
    (t limit : Word w) (f : Frame w k) (hf : Incoming P s t f)
    (bs : List (List (TeamRAM.Event w))) (hl : TeamRAM.Local P s bs.flatten)
    (hc : t.val + cost bs.flatten ≤ limit.val) :
    ∃ fs : List (Frame w k), Chain P limit f bs fs ∧ fs.length = bs.length ∧
      (bs ≠ [] → fs.getLast? = some (.accepted (RAMTape.PublicExprMachine.packed w (t.val+cost bs.flatten)))) := by
  induction bs generalizing s t f with
  | nil => exact ⟨[], rfl, rfl, fun h => (h rfl).elim⟩
  | cons x xs ih =>
    have hfull : cost (x :: xs).flatten = cost x + cost xs.flatten := RAMBuckets.cost_append _ _ _
    have hx : t.val + cost x ≤ limit.val := by rw [hfull] at hc; omega
    obtain ⟨s', hrest, hnext⟩ := nextFrame_spec P s t limit f hf x xs.flatten hl hx
    let t' := RAMTape.PublicExprMachine.packed w (t.val + cost x)
    let next := capture P s' t'
    have ht' : t'.val = t.val+cost x := RAMTape.PublicExprMachine.packed_val (hx.trans_lt limit.isLt)
    have htail : t'.val+cost xs.flatten ≤ limit.val := by rw [hfull] at hc; omega
    obtain ⟨fs, hv, hlen, hend⟩ := ih s' t' next (incoming_capture ..) hrest htail
    refine ⟨next :: fs, ⟨hnext, hv⟩, by simp [hlen], fun _ => ?_⟩
    rw [hfull, ← Nat.add_assoc, ← ht']
    cases xs with
    | nil =>
      have hf' : fs = [] := hv
      subst fs
      have hstop : P s' = .accept := hrest
      simp [cost, RAMBuckets.cost, next, capture, hstop]
    | cons y ys =>
      have he := hend (by simp)
      simp [List.getLast?_cons, he]

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput.Entry

open VPVNP BurstRAM RAMTape RAMSerialization TeamTapeInputEmit.Setup

/-- Parser workspace, public staging parameters and physical record buffer. -/
abbrev Port := TeamTapeInput.Port ⊕ TeamTapeInputEmit.Setup.Port

abbrev peekPort : Port := .inl (.peek .input)
abbrev dataPort : Port := .inl (.cut .header)
abbrev incidentPort : Port := .inl (.cut .incident)

/-- The emitter consumes the extracted initialization segment directly from the parser. -/
def setupPort : TeamTapeInputEmit.Setup.Port → Port
  | .emit .bits => dataPort
  | p => .inr p

def taggedPorts (dst : Port) : Option Unit → Port
  | none => peekPort
  | some _ => dst

def tagged (dst : Port) : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts (taggedPorts dst)

def decodePorts : AffinePin.Index.Port → Port
  | .bits => .inl .bits
  | .high => .inl .high
  | .index => .inr .bucket
  | .tmp => .inl .scratch

/-- Parse both public staging fields, expanding the bucket capacity to a unary tally. -/
def readSetup : FiniteRoutine Port :=
  ((tagged (.inr .start)).followedBy (tagged (.inl .bits))).followedBy
    (AffinePin.Index.decode.onPorts decodePorts)

/-- Public staging fields as they appear in the literal, before any variable literal bits. -/
def setupBits (w n a H : ℕ) : List Bool :=
  Evaluator.InputBank.fieldBits (BurstRAM.wordBits (TeamTapeInputEmit.word w a)) ++
    Evaluator.InputBank.fieldBits (TeamTapeInput.digits n H)

/-- The full deterministic public-input and initialization procedure. -/
def program : FiniteRoutine Port :=
  ((TeamTapeInput.program.onPorts Sum.inl).followedBy readSetup).followedBy
    ((TeamTapeInputEmit.Setup.setup.onPorts setupPort).followedBy
      (TeamTapeInputEmit.program.onPorts (setupPort ∘ TeamTapeInputEmit.Setup.Port.emit)))

end TeamTapeInput.Entry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputEmitChunks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMSerialization

theorem probes_ofFn (w a n : ℕ) (f : Fin n → Bool) :
    probes w a (List.ofFn f) = List.ofFn (fun i : Fin n => probe w (a+i.val) (f i)) := by
  induction n generalizing a with
  | zero => simp [probes]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [probes, Fin.val_zero, Nat.add_zero, Fin.val_succ, ih]
    apply congrArg (_ :: ·)
    apply congrArg List.ofFn
    funext i
    rw [show a+1+i.val = a+(i.val+1) by omega]

/-- Absolute start of row `i`, after all physically preceding header bits. -/
def rowStart {n : ℕ} (chunks : Fin n → List Bool) (i : Fin n) : ℕ :=
  ((List.ofFn chunks).take i.val).flatten.length

/-- Memory on time-zero input words, extended by zero past the prescribed header. -/
def headerWord (w : ℕ) (bs : List Bool) (i : ℕ) : Word w :=
  word w (bs[i]?.getD false).toNat

/-- The four-word probes reconstructed from the local header bits are precisely the
records of the paper's time-zero initialization accesses from zero memory. -/
theorem probes_initialization (w : ℕ) (bs : List Bool) :
    probes w 0 bs = TeamRecords.transcript (fun _ => 0)
      (TeamRecords.initialization bs.length (headerWord w bs)) := by
  have h := TeamRecords.transcript_initialization bs.length (headerWord w bs) []
  simp only [List.append_nil, TeamRecords.transcript] at h
  have enumerated := probes_ofFn w 0 bs.length (fun i => bs[i.val])
  rw [List.ofFn_getElem] at enumerated
  rw [h, enumerated]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < bs.length := by simpa using hi
    simp [probe, headerWord, List.getElem?_eq_getElem hi']

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockPC
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClockPC

open VPVNP RAMTape BurstRAM TeamTapeHandoff

variable {w p k : ℕ}

/-- A fixed instruction label, a propagated halt or a rejecting bad PC. -/
inductive Outcome (p : ℕ) where
  | live (pc : Fin p) | accepted | reject
  deriving DecidableEq, Fintype

/-- The PC accumulator is a fixed program label or the out-of-range marker. -/
inductive State (p : ℕ) where
  | status | restoreTag (b : Bool) | reverse | save (b : Bool)
  | read (acc : Option (Fin p)) | put (acc : Option (Fin p)) (b : Bool)
  | done (result : Outcome p)
  deriving DecidableEq, Fintype

def outcome : Option (Fin p) → Outcome p
  | none => .reject
  | some i => .live i

/-- Exact program-label dispatch on the unsigned value of a word. -/
def lookup (p n : ℕ) : Outcome p := outcome (clip p n)

/-- This finite table depends on the instruction count and works for every width. -/
def code (p : ℕ) : StackCode Port (State p)
  | .status => .pop .tag (fun b => b.elim (.done .reject) .restoreTag)
  | .restoreTag b => .push .tag b (if b then .done .accepted else .reverse)
  | .reverse => .pop .pc (fun b => b.elim (.read (clip p 0)) .save)
  | .save b => .push .tmp b .reverse
  | .read a => .pop .tmp (fun b => b.elim (.done (outcome a)) (fun bit => .put (extend bit a) bit))
  | .put a b => .push .pc b (.read a)
  | .done .reject => .halt false
  | .done _ => .halt true

def pcBank (tag pc tmp : List Bool) : Stacks Port
  | .tag => tag
  | .pc => pc
  | .tmp => tmp

def digit (n : ℕ) (b : Bool) := 2 * n + b.toNat

/-- The names of the three physical stacks in the receiver's decoded bank. -/
def framePorts : Port → Codec.Port k
  | .tag => .tag
  | .pc => .field 0
  | .tmp => .tmp

/-- A PC packed from any actual label is recovered exactly when the program fits the width. -/
theorem lookup_packed (pc : Fin p) (fits : p ≤ 2 ^ w) :
    lookup p (PublicExprMachine.packed w pc.val).val = .live pc := by
  rw [PublicExprMachine.packed_val (pc.isLt.trans_le fits)]
  simp [lookup, outcome, clip, pc.isLt]

end TeamLocalClockPC

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamOpcodeSelect
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcodeSelect

open VPVNP BurstRAM RAMTape

variable {r k w a : ℕ}

def routine : TeamLocalClockPC.Outcome a → Option (Fin a)
  | .live j => some j
  | .accepted | .reject => none

/-- Selector entry, the finite index decoder, and the possibly missing routine label. -/
inductive State (a : ℕ) where
  | enter
  | scan (q : TeamLocalClockPC.State a)
  | done (j : Option (Fin a))
  deriving Fintype

/-- The temporary live-status bit and reversal scratch use separate ISA work
ports. The decoded word is the opcode's designated live RAM register. -/
def ports (idReg : Fin r) : TeamLocalClockPC.Port → ISA.Port r k
  | .tag => .work 14
  | .pc => .reg idReg
  | .tmp => .work 15

/-- Push a live-status bit, decode the complete word, then pop just that status
bit before continuing. The library size and register label are fixed in the code. -/
def code (a : ℕ) (idReg : Fin r) : StackCode (ISA.Port r k) (State a)
  | .enter => .push (.work 14) false (.scan .status)
  | .scan (.done out) => .pop (.work 14) (fun _ => .done (routine out))
  | .scan q => (TeamLocalClockPC.code a q).rename (ports idReg) State.scan
  | .done j => .halt j.isSome

end TeamOpcodeSelect

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISADispatch
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {v w p r k : ℕ}

/-- Dispatcher states for program-counter entry, execution of its preparation routine,
instruction exit, and typed callback. -/
abbrev State (T : Template p r k) :=
  Fin p ⊕ ((i : Fin p) × (prepare (T.code i)).State) ⊕ Fin p ⊕ Callback p r

/-- Enter the fixed table at the given program counter. -/
def entry (T : Template p r k) (pc : Fin p) : State T := .inl pc

/-- Embed a typed instruction exit in the dispatcher state space. -/
def callback (T : Template p r k) (cb : Callback p r) : State T := .inr (.inr (.inr cb))

def localState (T : Template p r k) (i : Fin p) (q : (prepare (T.code i)).State) : State T :=
  .inr (.inl ⟨i, q⟩)

def finishState (T : Template p r k) (i : Fin p) : State T := .inr (.inr (.inl i))

/-- Identify precisely the outer-controller callback boundaries. -/
def resume? (T : Template p r k) : State T → Option (Callback p r)
  | .inr (.inr (.inr cb)) => some cb
  | _ => none

@[simp] theorem resume_callback (T : Template p r k) (cb : Callback p r) :
    resume? T (callback T cb) = some cb := rfl

@[simp] theorem resume_entry (T : Template p r k) (i : Fin p) : resume? T (entry T i) = none := rfl

def finishOp (T : Template p r k) (i : Instr v p r k) : StackOp (Port r k) (State T) :=
  match i with
  | .jumpEq .. | .jumpLt .. => .pop (.work 0) fun flag => callback T (exitFor i (flag.getD false))
  | _ => .goto (callback T (exitFor i false))

/-- The complete deterministic dispatch table, with callbacks initially
represented by halts. Linking replaces their behavior in the caller. -/
def code (T : Template p r k) : StackCode (Port r k) (State T)
  | .inl i => .goto (localState T i (prepare (T.code i)).body.entry)
  | .inr (.inl ⟨i, q⟩) => ((prepare (T.code i)).body.code q).rename id
      (fun next => next.elim (finishState T i) (localState T i))
  | .inr (.inr (.inl i)) => finishOp T (T.code i)
  | .inr (.inr (.inr _)) => .halt true

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteOutputClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {k : ℕ} {Q F : Type*} [Fintype Q] [Field F] [Fintype F]

/-- An accepting state in the ready phase supplies its value to the finite-field writer. -/
def phaseWeight (w : Q → F) : Phase k Q → F
  | .ready q => w q
  | _ => 0

/-- Literal tape table for the elementary field-valued stack interpreter. -/
noncomputable abbrev machine (code : StackCode (Fin k) Q) (w : Q → F) (start : Q) : Program :=
  FieldTape.machine (.ready start) (rows code) (phaseWeight w)

noncomputable abbrev physical (code : StackCode (Fin k) Q) (w : Q → F) (start : Q)
    (ticks : ℕ) (q : Q) (s : Stacks (Fin k)) : F :=
  FieldTape.value (.ready start) (rows code) (phaseWeight w) ticks (.ready q)
    (tapeList (packed s)) (tapeList [])

variable {K S : Type} [Fintype K] [DecidableEq K] [Fintype S]

/-- The fixed program that installs the length-dependent source fuel before the interpreter. -/
noncomputable def clockedMachine (input : K) (u : ℕ) (src : StackCode K S) (w : S → F) (start : S) : Program :=
  machine (labeledCode (TeamClocked.Port.user input) (TeamClocked.code input u src start))
    (clockWeight input u w) (.inl (TeamClocked.startup input u).body.entry)

end FieldStack

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamOpcodeDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcode.Dispatch

open VPVNP.RAMTape VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {p r k m w : ℕ}

/-- Control states for the ordinary dispatcher, the divisor check and its typed exits. -/
inductive Label (P : Program p r k m) where
  | enter (pc : Fin p)
  | preflight (pc : Fin p) (operand : Fin r) (q : SuccessorEnds.State)
  | select (idReg address length : Fin r) (next : Fin p) (q : TeamOpcodeSelect.State m)
  | isa (q : ISA.State P.base)
  | exit (out : Exit p r m)
  deriving Fintype

/-- The arithmetic preparation table, independent of the runtime word width. -/
def rows (P : Program p r k m) : StackCode (ISA.Port r k) (Label P)
  | .enter pc => match P.tag pc with
    | .sign b next => .goto (.exit (.sign b next))
    | .call j a l next => .goto (.exit (.call j a l next))
    | .callReg idReg a l next => .goto (.select idReg a l next .enter)
    | .native => let i := P.base.code pc
                 if permitted i then match divisor i with
                   | some y => .goto (.preflight pc y (.read false false))
                   | none => .goto (.isa (ISA.entry P.base pc))
                 else .goto (.exit (.native .reject))
  | .preflight pc _ (.done _ nz) =>
    .goto (if nz then .isa (ISA.entry P.base pc) else .exit (.native .reject))
  | .preflight pc operand q =>
    (SuccessorEnds.code (.reg operand) (.work 15) q).rename id (Label.preflight pc operand)
  | .select _ a l next (.done j) => .goto (.exit (selectedExit j a l next))
  | .select idReg a l next q => (TeamOpcodeSelect.code m idReg q).rename id (Label.select idReg a l next)
  | .isa q => match ISA.resume? P.base q with
    | none => (ISA.code P.base q).rename id Label.isa
    | some cb => .goto (.exit (.native cb))
  | .exit _ => .halt true

end TeamOpcode.Dispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamMemoryCallback
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamMemoryCallback

open VPVNP RAMTape BurstRAM RAMSerialization TeamPrivateFragment TeamProbeEmit

variable {r k w H : ℕ}

/-- Register operands of an ordinary shared-memory instruction. -/
inductive Op (r : ℕ) where
  | load (dst address : Fin r)
  | store (address src : Fin r)
  deriving DecidableEq, Fintype

/-- Register whose original word addresses the external probe. -/
def Op.addr : Op r → Fin r | .load _ a | .store a _ => a

/-- The register file, physical paired-probe buffer, probe tick, and reusable copy scratch. -/
abbrev Port (r k : ℕ) := ISA.Port r k ⊕ TeamProbeEmit.Port ⊕ Bool

abbrev isa (p : ISA.Port r k) : Port r k := .inl p
abbrev emit (p : TeamProbeEmit.Port) : Port r k := .inr (.inl p)
abbrev word (p : Operand) : Port r k := emit (.operand p)
abbrev tick : Port r k := .inr (.inr false)
abbrev temp : Port r k := .inr (.inr true)

def src (op : Op r) : Port r k :=
  match op with | .load .. => word .before | .store _ reg => isa (.reg reg)

/-- Original register and tick values and a possibly reused probe buffer. -/
structure Ready (hw : 2 ≤ w+1) (H : ℕ) (pub : Fin k → Word w) (reg : Fin r → Word w)
    (t : Word w) (rs : List (WordRecord (w+1))) (s : Stacks (Port r k)) : Prop where
  /-- Register, public, and arithmetic work ports form a clean instruction boundary. -/
  registers : s ∘ isa = ISA.bank pub 0 reg []
  /-- Tick of the probe, starting at one in the global run. -/
  time : s tick = BurstRAM.wordBits t
  /-- Scratch used by copies and the binary guess is blank. -/
  tmp : s temp = []
  /-- Reused operand ports hold at most one logical word apiece. -/
  short : ∀ i, (s (word i)).length ≤ w
  /-- The scratch of the widening routine is blank. -/
  scratch : s (emit .temp) = []
  /-- All reused widened words fit the sorting width. -/
  lifted : ∀ i, (s (emit (.lifted i))).length ≤ w+1
  /-- Existing record prefix and remaining physical capacity. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ emit ∘ TeamProbeEmit.Port.buffer)
  /-- The five reusable serialization words fit the physical width. -/
  fields : ∀ j, (s (emit (.buffer (.field j)))).length ≤ w+1

def pre (op : Op r) : FiniteRoutine (Port r k) :=
  ((TeamWords.assign (isa (.reg op.addr)) (word .address) temp).followedBy
    (TeamWords.assign tick (word .tick) temp)).followedBy (SliceArithmetic.CallClear.clear (word .before))

def begun (s : Stacks (Port r k)) (op : Op r) : Stacks (Port r k) :=
  Function.update (Function.update (Function.update s (word .address) (s (isa (.reg op.addr)))) (word .tick)
    (s tick)) (word .before) []

/-- Words in the RAM probe, including the previous word on a store. -/
def operands (op : Op r) (reg : Fin r → Word w) (t old : Word w) : Operand → Word w
  | .address => reg op.addr | .tick => t | .before => old
  | .after => match op with | .load .. => old | .store _ i => reg i

/-- Architectural register update after the memory probe. -/
def registers (op : Op r) (reg : Fin r → Word w) (old : Word w) : Fin r → Word w :=
  match op with | .load dst _ => Function.update reg dst old | .store .. => reg

/-- The two physical slots to append, on the widened sorter wires. -/
def pair (op : Op r) (reg : Fin r → Word w) (t old : Word w) : List (WordRecord (w+1)) :=
  let z := operands op reg t old
  TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z)

def setResult (op : Op r) : FiniteRoutine (Port r k) :=
  match op with | .load dst _ => TeamWords.assign (word .before) (isa (.reg dst)) temp | .store .. => .ret

def post (op : Op r) : FiniteRoutine (Port r k) :=
  ((TeamWords.assign (src op) (word .after) temp).followedBy (TeamProbeEmit.program.onPorts emit)).followedBy
    (setResult op)

abbrev guessed (s : Stacks (Port r k)) (op : Op r) (old : Word w) :=
  Function.update (begun s op) (word .before) (BurstRAM.wordBits old)

/-- Embedded stack labels of one complete ordinary load or store. -/
inductive Label (k : ℕ) (op : Op r) where
  | setup (q : (pre (k := k) op).State)
  | guess (q : TeamGuessWord.State)
  | finish (q : (post (k := k) op).State)
  | done
  deriving Fintype

def guessPort : TeamGuessWord.Port → Port r k
  | .width => word .address | .saved => temp | .out => word .before

/-- Physical stack machine for one adaptive shared-memory load or store. -/
def code (op : Op r) : StackCode (Port r k) (Label k op)
  | .setup q => ((pre op).body.code q).rename id (fun z => z.elim (.guess .scan) Label.setup)
  | .guess .done => .goto (.finish (post op).body.entry)
  | .guess q => (TeamGuessWord.code q).rename guessPort Label.guess
  | .finish q => ((post op).body.code q).rename id (fun z => z.elim .done Label.finish)
  | .done => .halt true

/-- Entry point for the opcode controller before consuming any guessed old-word bits. -/
def entry (op : Op r) : Label k op := .setup (pre op).body.entry

end TeamMemoryCallback

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k m : ℕ}

/-- Work port layout of the callback loop. The private burst cap is a read-only parameter. -/
inductive Port (r k : ℕ) where
  | isa (port : ISA.Port r k)
  | meter (port : ISA.Port 6 0)
  | stamp | copyScratch | maxBurst
  deriving DecidableEq, Fintype

/-- Put the logged architectural bank and the six-word clock bank at disjoint physical ports. -/
def banks (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r) (reg : Fin 6 → Word w)
    (maxBurst : Word w) (stamp : List Bool) : Stacks (Port r k)
  | .isa u => ISA.configBank pub s u
  | .meter u => ISA.bank Fin.elim0 0 reg [] u
  | .stamp => stamp
  | .copyScratch => []
  | .maxBurst => wordBits maxBurst

/-- Canonical instruction entry; no previous probe data or transient burst word is available. -/
def bank (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (H left elapsed maxBurst : Word w) :
    Stacks (Port r k) := banks pub s.logged (chargeRegisters H left elapsed 0) maxBurst []

/-- Replace a word stack from a disjoint read-only source, preserving its bit order. -/
def assign (src dst : Port r k) : FiniteRoutine (Port r k) :=
  (SliceArithmetic.CallClear.clear dst).followedBy
    (SuccessorFields.prependCopy src dst Port.copyScratch)

/-- The chosen private-call length is the current word in the named register. -/
def stageLength (length : Fin r) : FiniteRoutine (Port r k) := assign (.isa (.reg length)) (.meter (.reg 3))

/-- Clear the staged burst and arithmetic result words to the canonical zero word. -/
def clearMeter : FiniteRoutine (Port r k) :=
  ((ISA.loadLiteral 0 (3 : Fin 6)).followedBy (ISA.loadLiteral 0 (5 : Fin 6))).onPorts Port.meter

/-- After a successful charge, subtract the private burst length from the new elapsed
tick. This recovers the first probe time, one past the previous logical tick. -/
def finishCharge : FiniteRoutine (Port r k) :=
  (((Arithmetic.sub.code 5 2 3).onPorts Port.meter).followedBy
    (SuccessorFields.prependCopy (.meter (.reg 5)) Port.stamp Port.copyScratch)).followedBy clearMeter

end TeamLocalClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Loop

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k m : ℕ}

/-- Static kind of an instruction at the point where its tick guard runs. -/
inductive Kind (r : ℕ) where
  | accept | reject | ordinary | burst (length : Fin r)
  deriving Fintype

/-- Native halts and forbidden opcodes are terminal; private macros take their burst
length from the named live register. -/
def kind (P : TeamOpcode.Program p r k m) (pc : Fin p) : Kind r :=
  match P.tag pc with
  | .call _ _ len _ | .callReg _ _ len _ => .burst len
  | .sign .. => .ordinary
  | .native => match P.base.code pc with
    | .accept => .accept
    | .reject | .loadPrivate .. | .storePrivate .. | .returnState .. => .reject
    | _ => .ordinary

/-- A refusal retains the fetched PC for the successor; a checked opcode exit requests
the actual callback with its freshly prepared architectural state. -/
inductive Exit (p r m : ℕ) where
  | accepted | reject | handoff (pc : Fin p) | callback (out : TeamOpcode.Exit p r m)
  deriving Fintype

/-- All labels of the fixed pre-callback code. -/
inductive Label (P : TeamOpcode.Program p r k m) where
  | enter (pc : Fin p)
  | size (pc : Fin p) (len : Fin r) (q : SuccessorCap.State)
  | stage (pc : Fin p) (len : Fin r) (q : (stageLength (k := k) len).State)
  | check (pc : Fin p) (q : StepState)
  | clear (out : Exit p r m) (q : (clearMeter (r := r) (k := k)).State)
  | finish (pc : Fin p) (q : (finishCharge (r := r) (k := k)).State)
  | opcode (q : TeamOpcode.Dispatch.Label P)
  | exit (out : Exit p r m)
  deriving Fintype

def sizePorts (len : Fin r) : TapeWord.ScanPort → Port r k
  | .left => .isa (.reg len)
  | .right => .maxBurst
  | .tmp => .meter (.work 0)
  | .out => .meter (.work 1)

def sizeLabel {P : TeamOpcode.Program p r k m} (pc : Fin p) (len : Fin r) :
    SuccessorCap.State → Label P
  | .done ok => if ok then .stage pc len (stageLength len).body.entry else .exit .reject
  | q => .size pc len q

def checkLabel {P : TeamOpcode.Program p r k m} (pc : Fin p) : StepState → Label P
  | .done .handoff => .clear (.handoff pc) clearMeter.body.entry
  | .done .reject => .clear .reject clearMeter.body.entry
  | .done .execute => .finish pc finishCharge.body.entry
  | q => .check pc q

def opcodeLabel {P : TeamOpcode.Program p r k m} : TeamOpcode.Dispatch.Label P → Label P
  | .exit out => .exit (.callback out)
  | q => .opcode q

/-- The physical guard, charge, timestamp preparation and opcode dispatch share one table.
Its labels depend on the fixed program, not on the word width or processor length. -/
def rows (P : TeamOpcode.Program p r k m) : StackCode (Port r k) (Label P)
  | .enter pc => .goto (match kind P pc with
    | .accept => .exit .accepted
    | .reject => .exit .reject
    | .ordinary => .check pc (.guard (.scan false (.left true)))
    | .burst len => .size pc len (.left true))
  | .size pc len q => (SuccessorCap.code q).rename (sizePorts len) (sizeLabel pc len)
  | .stage pc len q => ((stageLength len).body.code q).rename id
      (fun u => u.elim (.check pc (.guard (.scan false (.left true)))) (.stage pc len))
  | .check pc q => (stepCode q).rename Port.meter (checkLabel pc)
  | .clear out q => (clearMeter.body.code q).rename id (fun u => u.elim (.exit out) (.clear out))
  | .finish pc q => (finishCharge.body.code q).rename id
      (fun u => u.elim (.opcode (.enter pc)) (.finish pc))
  | .opcode q => (TeamOpcode.Dispatch.rows P q).rename Port.isa opcodeLabel
  | .exit _ => .halt false

/-- Exact callback and physical bank produced after guard/charge for one staged opcode.
A refused handoff restores the entire entry bank. -/
def afterGuard (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed q max : Word w) : Exit p r m × Stacks (Port r k) :=
  match decision H.val left.val q.val with
  | .handoff => (.handoff s.pc, bank pub s H left elapsed max)
  | .reject => (.reject, bank pub s H left elapsed max)
  | .execute => let prep := TeamOpcode.prepare P pub s
                (.callback prep.1, banks pub prep.2 (chargeRegisters (packed w (H.val-(1+q.val)))
                  (packed w (left.val-(1+q.val))) (packed w (elapsed.val+(1+q.val))) 0)
                  max (wordBits (packed w (elapsed.val+1))))

/-- Native terminal instructions bypass charging; all other instructions use the pre-fetched
length, and a private call above the read cap is rejected before entering the guard. -/
def result (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) : Exit p r m × Stacks (Port r k) :=
  match kind P s.pc with
  | .accept => (.accepted, bank pub s H left elapsed max)
  | .reject => (.reject, bank pub s H left elapsed max)
  | .ordinary => afterGuard P pub s H left elapsed 0 max
  | .burst len => if s.reg len ≤ max then afterGuard P pub s H left elapsed (s.reg len) max
    else (.reject, bank pub s H left elapsed max)

end TeamLocalClock.Loop

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockStartupLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff

variable {p r k w : ℕ}

/-- Physical startup stacks beside the architecture and meter. -/
inductive Port (r k : ℕ) where
  | wire | width | tmp | tag | pc | clock (u : TeamLocalClock.Port r k)
  deriving DecidableEq, Fintype

/-- The first word is the PC, the middle words are ISA registers and the last is elapsed time. -/
def fieldPort : Fin (r + 2) → Port r k :=
  Fin.cons .pc (Fin.snoc (fun i => .clock (.isa (.reg i))) (.clock (.meter (.reg 2))))

/-- Installation of the canonical frame decoder at the startup bank. -/
def codecPorts : Codec.Port r → Port r k
  | .field i => fieldPort i
  | .wire => .wire
  | .width => .width
  | .tmp => .tmp
  | .tag => .tag

def sourcePort : Port r k → Codec.Port r
  | .clock (.isa (.reg i)) => .field i.castSucc.succ
  | .clock (.meter (.reg _)) => .field (Fin.last r).succ
  | .pc => .field 0
  | .wire => .wire
  | .width => .width
  | .tmp => .tmp
  | .tag => .tag
  | .clock _ => .tmp

/-- Architectural register values recovered from a canonical incoming frame. -/
def registers : Frame w r → Fin r → Word w
  | .live _ regs _ => regs
  | .accepted _ => fun _ => 0

def pcWord : Frame w r → Word w
  | .live pc _ _ => pc
  | .accepted _ => 0

/-- Bank after a decoded frame has been installed, with the public local block and global count. -/
def decoded (pub : Fin k → Word w) (f : Frame w r) (H global max : Word w)
    (suffix : List Bool) : Stacks (Port r k)
  | .wire => suffix
  | .width => List.replicate w true
  | .tag => [f.halted]
  | .pc => wordBits (pcWord f)
  | .tmp => []
  | .clock (.isa u) => ISA.bank pub 0 (registers f) [] u
  | .clock (.meter u) => ISA.bank Fin.elim0 0 (chargeRegisters H global f.elapsed 0) [] u
  | .clock .stamp | .clock .copyScratch => []
  | .clock .maxBurst => wordBits max

/-- The entry stack bank contains raw incident bits, public initialization words and
empty decoder destinations. It depends only on the raw message and public parameters. -/
noncomputable def input (pub : Fin k → Word w) (H limit max : Word w) (raw : List Bool) :
    Stacks (Port r k) :=
  installStacks codecPorts (decoded pub (.accepted 0) H limit max []) (Codec.incoming r w raw)

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamEventRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamEventRecords

open VPVNP RAMSerialization TeamRAM
open BurstRAM (Word Memory)
variable {w : ℕ}

/-- Reconstruct the four fields at an instruction from its chosen previous words. -/
def eventFields (t : ℕ) (e : Event w) : List (TeamRecords.Record (Word w)) :=
  List.zipWith TeamRecords.Access.record (e.action.accesses t) e.old

/-- Chronological concatenation of the fields produced at each charged instruction. -/
def historyFields : ℕ → List (Event w) → List (TeamRecords.Record (Word w))
  | _, [] => []
  | t, e :: es => eventFields t e ++ historyFields (t+(1+e.action.extra)) es

theorem zip_old {α : Type*} («as» : List (TeamRecords.Access α)) (vs : List α)
    (h : «as».length = vs.length) :
    («as».zipWith TeamRecords.Access.record vs).map TeamRecords.Record.before = vs ∧
      TeamRecords.Matches «as» («as».zipWith TeamRecords.Access.record vs) := by
  induction «as» generalizing vs with
  | nil => have he := List.length_eq_zero_iff.mp h.symm; subst vs; exact ⟨rfl,.nil⟩
  | cons a «as» ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      obtain ⟨ho,hm⟩ := ih vs (Nat.succ.inj h)
      exact ⟨congrArg (v :: ·) ho,.cons rfl hm⟩

/-- The number of probes specified by an action is independent of its starting clock. -/
theorem access_length (act : TeamTranscript.Action (Word w)) (t : ℕ) :
    (act.accesses t).length = match act with
      | .ordinary none => 0
      | .ordinary (some _) => 1
      | .burst _ q => q := by
  cases act with
  | ordinary v => cases v <;> rfl
  | burst a q =>
    change (TeamRecords.readBurst (Word := Word w) a t q).length = q
    induction q generalizing a t with
    | zero => rfl
    | succ q ih => exact congrArg (·+1) (ih (t+1) (a+1))

/-- Each locally executed instruction supplies exactly one previous word per access. -/
theorem arity_of_advance {S : Type*} (i : Instr w S) (e : Event w) (next : S)
    (act : i.action = some e.action) (go : i.advance e.choices e.old = some (next,e.sign))
    (t : ℕ) : (e.action.accesses t).length = e.old.length := by
  rcases e with ⟨ac,vs,bs,sg⟩
  cases i with
  | accept | reject => contradiction
  | call a q run nxt =>
    change (if a.val+q ≤ 2^w then some (.burst a.val q) else none) = some ac at act
    split at act <;> try contradiction
    cases act
    change (if vs.length = q then (run vs bs).map _ else none) = some _ at go
    split at go <;> try contradiction
    rw [access_length]; exact ‹vs.length=q›.symm
  | localStep nxt sign | choose nxt | load a nxt | store a v nxt =>
    cases act
    cases vs with
    | nil => cases bs <;> first | rfl | contradiction
    | cons v vs =>
      cases bs with
      | nil => cases vs <;> first | rfl | contradiction
      | cons b bs => cases bs <;> cases vs <;> first | rfl | contradiction

/-- Local register replay has the exact per-event word counts, including signed calls. -/
theorem arity_of_local {S : Type*} {P : S → Instr w S} {s : S} {es : List (Event w)}
    (h : Local P s es) : ∀ e ∈ es, ∀ t, (e.action.accesses t).length = e.old.length := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    obtain ⟨act,next,go,rest⟩ := h
    intro f hf t
    rcases List.mem_cons.mp hf with rfl | hf
    · exact arity_of_advance _ _ _ act go t
    · exact ih rest _ hf t

/-- A physically reconstructed history satisfies both local field matching and the exact
segmentation and old-word readout required by the native RAM path predicate. -/
theorem history_spec (t : ℕ) (es : List (Event w))
    (arity : ∀ e ∈ es, ∀ i, (e.action.accesses i).length = e.old.length) :
    TeamRecords.Matches (TeamTranscript.probes Event.action t es) (historyFields t es) ∧
      Claims t es (historyFields t es) := by
  induction es generalizing t with
  | nil => exact ⟨.nil,rfl⟩
  | cons e es ih =>
    have hs := arity e (.head _) t
    obtain ⟨fields,matchHead⟩ := zip_old (e.action.accesses t) e.old hs
    obtain ⟨matchTail,claimsTail⟩ := ih (t+(1+e.action.extra))
      (fun x hx => arity x (List.mem_cons_of_mem _ hx))
    have hlen : (eventFields t e).length = (e.action.accesses t).length := matchHead.length_eq.symm
    refine ⟨List.rel_append matchHead matchTail, ?_⟩
    simpa only [Claims,historyFields,←hlen,List.take_left,List.drop_left] using And.intro (show (eventFields t e).map TeamRecords.Record.before = e.old from fields) claimsTail

theorem zip_eq_of_matches {α : Type*} {«as» : List (TeamRecords.Access α)} {rs : List (TeamRecords.Record α)}
    (h : TeamRecords.Matches «as» rs) :
    «as».zipWith TeamRecords.Access.record (rs.map TeamRecords.Record.before) = rs := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons h.symm ih

/-- The matched, segmented chronological fields are uniquely reconstructed from the
actual instruction events, with no freedom in any sorting payload. -/
theorem history_eq_of_claims (t : ℕ) (es : List (Event w)) (rs : List (TeamRecords.Record (Word w)))
    (matchRows : TeamRecords.Matches (TeamTranscript.probes Event.action t es) rs)
    (claims : Claims t es rs) : historyFields t es = rs := by
  induction es generalizing t rs with
  | nil => exact claims.symm
  | cons e es ih =>
    let n := (e.action.accesses t).length
    obtain ⟨fields,rest⟩ := claims
    have h := List.forall₂_take n matchRows
    have h' := List.forall₂_drop n matchRows
    simp only [TeamTranscript.probes,n,List.take_left] at h
    simp only [TeamTranscript.probes,n,List.drop_left] at h'
    have one : eventFields t e = rs.take n := by
      unfold eventFields
      rw [← fields]
      exact zip_eq_of_matches h
    rw [historyFields,one,ih _ _ h' rest,List.take_append_drop]

/-- Exact chronological memory correctness of the reconstructed event fields. -/
theorem history_eq_transcript_iff {S : Type*} {P : S → Instr w S} {s : S} {es : List (Event w)}
    (localRun : Local P s es) (m : Memory w) (t : ℕ) :
    historyFields t es = TeamRecords.transcript m (TeamTranscript.probes Event.action t es) ↔ Correct m es := by
  have hc := (history_spec t es (arity_of_local localRun)).2
  rw [← claims_transcript_iff m t es]
  exact ⟨fun h => h ▸ hc, history_eq_of_claims t es _ (TeamRecords.matches_transcript ..)⟩

/-- Consecutive blocks reassemble at their charged global times, even if either block is
empty. The result is independent of where the legal handoffs were placed. -/
theorem history_append (t : ℕ) (xs ys : List (Event w)) :
    historyFields t (xs++ys) = historyFields t xs ++
      historyFields (t + RAMBuckets.cost (fun e => e.action.extra) xs) ys := by
  induction xs generalizing t with
  | nil => simp [historyFields,RAMBuckets.cost]
  | cons e es ih =>
    simp only [List.cons_append,historyFields,ih,RAMBuckets.cost,List.append_assoc]
    simp only [Nat.add_assoc]

/-- The physical read/write fields seen after deserializing the sorter's paired slots. -/
def physicalFields (t : ℕ) (e : Event w) : List (RAMMemory.Record (Word (w+1))) :=
  ((eventFields t e).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair

def pack (x : RAMMemory.Record (Word w)) : WordRecord w :=
  ⟨x.kind, Fin.ofNat (2^w) x.address, x.value, Fin.ofNat (2^w) x.startCost, Fin.ofNat (2^w) x.ordinal⟩

theorem pack_record (r : WordRecord w) : pack r.record = r := by
  obtain ⟨k,a,v,t,i⟩ := r
  have bounded (x : Word w) : Fin.ofNat (2^w) x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  simp only [pack,WordRecord.record,bounded]

/-- Typed sorter slots reconstructed from the physical fields. On every admitted memory
callback these are exactly the emitted words. -/
def physicalSlots (t : ℕ) (e : Event w) : List (WordRecord (w+1)) :=
  (physicalFields t e).map pack

/-- All physical slots appended by a local block at its charged starting tick. -/
def historySlots : ℕ → List (Event w) → List (WordRecord (w+1))
  | _, [] => []
  | t, e :: es => physicalSlots t e ++ historySlots (t+(1+e.action.extra)) es

/-- A verified decode determines the complete typed buffer append, without extra framing
or bounds hypotheses. -/
theorem physicalSlots_of_decode (t : ℕ) (e : Event w) (slots : List (WordRecord (w+1)))
    (h : slots.map WordRecord.record = physicalFields t e) : physicalSlots t e = slots := by
  rw [physicalSlots,← h,List.map_map]
  simp only [Function.comp_def,pack_record]
  exact List.map_id slots

end TeamEventRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortOneStage
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMSort RAMBoundary Boundary

/-- Prepare the stage's incident streams, visit every row under its phase and stride, then
expose the selected next block in forward order. -/
def program : FiniteRoutine Port :=
  (prepare.followedBy (SortLayerRows.program.onPorts Sum.inl)).followedBy advance

/-- A single callback for the schedule's nested phase and stride loops. -/
def layer : FiniteRoutine (SortSchedule.Port Port) := program.onPorts schedulePorts

variable {h d w : ℕ}

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstCallbackSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallbackSetup

open VPVNP BurstRAM RAMTape

variable {r w H : ℕ}

/-- Architectural sources, common emitter, entry guard and length decoder scratch. -/
inductive Port (r : ℕ)
  | reg (i : Fin r)
  | stamp | maxBurst
  | step (p : TeamBurstProbeStep.Port)
  | guard (p : TeamBurstGuard.Port)
  | high
  deriving DecidableEq, Fintype

abbrev word (k : TeamProbeEmit.Operand) : Port r := .step (TeamBurstProbeStep.word k)

abbrev tmp : Port r := .step (.probe .temp)

/-- The guard shares the probe address, the public cap, the countdown and private input. -/
def entryPorts : TeamBurstEntry.Port → Port r
  | .guard .address => word .address
  | .guard .cap => .maxBurst
  | .guard p => .guard p
  | .marks => .step .marks
  | .high => .high
  | .privateInput => .step .privateInput

/-- Exactly the reused stack locations erased before staging the burst. -/
def overwritten : List (Port r) :=
  [word .address, word .tick, word .before, word .after, tmp, .step .width, .step .saved,
   .step .marks, .step .privateReverse, .step .privateInput, .high, .guard .length,
   .guard .addressCopy, .guard .lengthCopy, .guard .capCopy, .guard .temp, .guard .flag]

/-- Physical precondition at a private-call opcode. Old word scratch may hold any word. -/
structure Ready (hw : 2 ≤ w+1) (H : ℕ) (addr len : Fin r) (a q tick cap : Word w)
    (rs : List (RAMSerialization.WordRecord (w+1))) (s : Stacks (Port r)) : Prop where
  /-- Current address register selected by the opcode. -/
  address : s (.reg addr) = wordBits a
  /-- Current length register selected by the opcode. -/
  length : s (.reg len) = wordBits q
  /-- First probe time supplied by the charging routine. -/
  time : s .stamp = wordBits tick
  /-- Public cap retained throughout the callback. -/
  capWord : s .maxBurst = wordBits cap
  /-- All discarded words and work stacks fit within the logical word width. -/
  short : ∀ i ∈ overwritten, (s i).length ≤ w
  /-- Widened emitter work registers from previous probes. -/
  lifted : ∀ i, (s (.step (.probe (.lifted i)))).length ≤ w+1
  /-- Already emitted physical slots in the sorter. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.step ∘ TeamBurstProbeStep.Port.probe ∘ TeamProbeEmit.Port.buffer)
  /-- Reused physical record fields fit the sorter width. -/
  fields : ∀ j, (s (.step (.probe (.buffer (.field j))))).length ≤ w+1

/-- Precise post-setup bank, including the new guesses' width template. -/
def prepared (addr len : Fin r) (s : Stacks (Port r)) : Stacks (Port r)
  | .step (.probe (.operand .address)) => s (.reg addr)
  | .step (.probe (.operand .tick)) => s .stamp
  | .step (.probe (.operand _)) | .step (.probe .temp) => []
  | .step .width => List.replicate (s .stamp).length true
  | .step .saved | .step .marks | .step .privateReverse | .step .privateInput | .high => []
  | .guard .length => s (.reg len)
  | .guard .addressCopy | .guard .lengthCopy | .guard .capCopy | .guard .temp | .guard .flag => []
  | p => s p

/-- Fixed finite table for staging two source registers and the first timestamp. -/
def program (addr len : Fin r) : FiniteRoutine (Port r) :=
  ((((SliceArithmetic.CallClear.cleanup overwritten).followedBy
    (SuccessorFields.prependCopy (.reg addr) (word .address) tmp)).followedBy
    (SuccessorFields.prependCopy (.reg len) (.guard .length) tmp)).followedBy
    (SuccessorFields.prependCopy .stamp (word .tick) tmp)).followedBy
    (WordCopy.mapWord tmp (.step .width) (fun _ => true) .stamp)

variable {hw : 2 ≤ w+1} {a q tick cap : Word w}
variable {rs : List (RAMSerialization.WordRecord (w+1))} {s : Stacks (Port r)}

end TeamBurstCallbackSetup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstCallback
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallback

open VPVNP BurstRAM RAMTape RAMSerialization
open TeamBurstCallbackSetup (Port Ready)

/-- Labels of the physical setup, range check and probe loop. The selected source registers
are fixed by the RAM instruction's two literal register indices. -/
inductive State {r : ℕ} (addr len : Fin r)
  | setup (z : (TeamBurstCallbackSetup.program addr len).State)
  | entry (z : TeamBurstEntry.program.State)
  | loop (z : TeamBurstProbe.LoopState)
  deriving Fintype

/-- Initial setup control of a fixed burst instruction. -/
def start {r : ℕ} (addr len : Fin r) : State addr len :=
  .setup (TeamBurstCallbackSetup.program addr len).body.entry

/-- Install all callback rows. A normal setup return enters the guard, a normal guard
return enters the loop, and the loop finishes at the supplied private-machine entry. -/
def rows {r : ℕ} {K R : Type} (addr len : Fin r) (ports : Port r → K)
    (label : State addr len → R) (resume : R) : State addr len → StackOp K R
  | .setup z => ((TeamBurstCallbackSetup.program addr len).body.code z).rename ports
      (Option.elim · (label (.entry TeamBurstEntry.program.body.entry)) (label ∘ State.setup))
  | .entry z => (TeamBurstEntry.program.body.code z).rename (ports ∘ TeamBurstCallbackSetup.entryPorts)
      (Option.elim · (label (.loop .test)) (label ∘ State.entry))
  | .loop z => TeamBurstProbe.rows (ports ∘ Port.step) (label ∘ State.loop) resume z

/-- Caller bank at the first loop test, with the fresh private input and the unary countdown. -/
def initialized {r : ℕ} (addr len : Fin r) (s : Stacks (Port r)) (q : ℕ) : Stacks (Port r) :=
  Function.update (TeamBurstCallbackSetup.prepared addr len s) (.step .marks) (List.replicate q true)

/-- Uniform cost bound for a successful deterministic prefix. -/
def entryCost (w q : ℕ) : ℕ := 60*(w+1) + (7*q+29*w+13)

/-- The last instruction counted in this bound reaches the rejecting halt label. -/
def rejectCost (w : ℕ) : ℕ := 60*(w+1) + (18*w+9)

/-- Reinsert a complete probe bank, retaining the caller's registers and guard scratch. -/
def withStep {r : ℕ} (s : Stacks (Port r)) (u : Stacks TeamBurstProbeStep.Port) : Stacks (Port r)
  | .step j => u j
  | j => s j

variable {r w H : ℕ} {hw : 2 ≤ w+1} {addr len : Fin r} {a q tick cap : Word w}
variable {rs : List (WordRecord (w+1))} {s : Stacks (Port r)}

variable {K R : Type} [DecidableEq K]

end TeamBurstCallback

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstProbeReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open TeamBurstProbeStep (Port Ready next pair word)

/-- The order of choices along the physical word-guesser path. -/
def choices {w : ℕ} (vs : List (Word w)) : List Bool :=
  vs.flatMap (fun v => (wordBits v).reverse)

/-- Uniform upper bound on one burst, including the final reversal of all collected bits. -/
def loopTime (w q previousBits : ℕ) : ℕ :=
  q*(206*w+233)+2*(previousBits+q*w)+2

end TeamBurstProbe

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPublicStartup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPublicStartup

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM

variable {w k : ℕ}

/-- Existing entry workspace and the logical public operand workspace. -/
abbrev Port (k : ℕ) := TeamTapeInput.Entry.Port ⊕ TeamPublicWords.Port k

abbrev peek : Port k := .inl (.inl (.peek .input))
abbrev start : Port k := .inl (.inr .start)
abbrev width : Port k := .inr .width
abbrev tmp : Port k := .inr .tmp

/-- The logical public-word reader consumes the literal remainder. -/
def readPort : TeamPublicWords.Port k → Port k
  | .input => peek
  | p => .inr p

def removeMarker : FiniteRoutine (Port k) :=
  FiniteRoutine.ofRoutine (Routine.popCase width (Routine.halt false) (Routine.halt false) Routine.ret)

/-- Measure the retained physical address width and decode each fixed public register. -/
def program (k : ℕ) : FiniteRoutine (Port k) :=
  ((WordCopy.mapWord tmp width (fun _ => true) start).followedBy removeMarker).followedBy
    ((TeamPublicWords.program k).onPorts readPort)

/-- The output of the fixed physical public-operand loader. -/
def loaded (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool) : Stacks (Port k)
  | .inl (.inl (.peek .input)) => tail
  | .inr .width => List.replicate w true
  | .inr (.pub i) => wordBits (pub i)
  | p => s p

end TeamPublicStartup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSitePorts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM

variable {r k m g d : ℕ}

/-- Persistent registers, the shared record emitter, and disjoint private scratch. -/
inductive Port (r k d : ℕ) where
  | clock (p : TeamLocalClock.Port r k)
  | burst (p : TeamBurstProbeStep.Port)
  | guard (p : TeamBurstGuard.Port)
  | high | privateTemp
  | track (p : TeamPrivateTape.Port d)
  deriving DecidableEq, Fintype

/-- The emitter used by ordinary and consecutive memory probes. -/
abbrev probe (p : TeamProbeEmit.Port) : Port r k d := .burst (.probe p)

/-- The adaptive RAM's word-register bank, shared with the clocked dispatcher. -/
abbrev isa (p : ISA.Port r k) : Port r k d := .clock (.isa p)

/-- Wire a load or store to the actual registers, cumulative timestamp and record buffer. -/
def memory : TeamMemoryCallback.Port r k → Port r k d
  | .inl p => isa p
  | .inr (.inl p) => probe p
  | .inr (.inr false) => .clock .stamp
  | .inr (.inr true) => .clock .copyScratch

/-- The native private input is the bit string physically assembled by the burst.
The tape workspaces and the loader's reversal scratch are inaccessible to ordinary RAM opcodes. -/
def privateTape : TeamPrivateInput.NativePort m g → Port r k (m*g)
  | .inl false => .burst .privateInput
  | .inl true => .privateTemp
  | .inr p => .track p

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSitePrivate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM TeamPrivateTape TeamPrivateFragment TeamSiteChoices

variable {Q Γ : Type} {m g w r k : ℕ}

/-- A fixed native private subroutine. Its architecture and code are independent
of the input length, the processor count and the clock. -/
structure Macro (Q Γ : Type) (m g : ℕ) where
  /-- Encoding of symbols on synchronized bit tracks. -/
  alphabet : Alphabet Γ g
  /-- Native symbol for each input bit. -/
  digit : Bool → Γ
  /-- Tape receiving the consecutive RAM words. -/
  inputTape : Fin m
  /-- Native program with deterministic transitions, private guesses and signed halts. -/
  table : TapeTable Q Γ m
  /-- Initial control state. -/
  start : Q

/-- Private initial tapes built from the actual values read by the burst. -/
def Macro.initial (M : Macro Q Γ m g) (vs : List (Word w)) : Fin (m*g) → Track :=
  tracks M.alphabet (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs))

/-- The native evaluator used in the outer RAM's instruction semantics. -/
noncomputable def Macro.eval (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) (bits : List Bool) :
    Option TeamRAM.Sign :=
  (TeamPrivateCall.evaluate (trackTable M.alphabet M.table) fuel M.start (M.initial vs) bits).map
    (fun z => TeamPrivateCall.sign z.1)

/-- The actual private machine reaches a native halt on every branch within the
given number of native clock checks. -/
def Macro.bounded (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) : Prop :=
  TeamPrivateValue.TapeStops M.table M.alphabet.blank fuel M.start
    (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs))

/-- Native macro compiler wired directly to the site burst input and its private scratch. -/
noncomputable def Macro.rows (M : Macro Q Γ m g) :
    StackCode (Port r k (m*g)) (TeamPrivateCompiler.Control Q m g) :=
  fun q => (TeamPrivateCompiler.code M.alphabet M.digit M.inputTape M.table M.start q).rename privateTape id

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Loop

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSiteChoices

variable {Q Γ : Type} {p r k a m g w : ℕ}

/-- The accepting sign multiplies in finite control, including absorbing zero. -/
def times : Option Bool → Option Bool → Option Bool
  | some b, some c => some (b ^^ c)
  | _, _ => none

/-- The stored sign represents the product of the signed integer path factors. -/
theorem value_times (b c : Option Bool) :
    (TeamPrivateCall.sign (times b c)).value = (TeamPrivateCall.sign b).value*(TeamPrivateCall.sign c).value := by
  rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> decide

/-- Actual port map for the private burst, using the live clock stamp and the
same record buffer as an ordinary load or store. -/
def burstPort {d : ℕ} : TeamBurstCallbackSetup.Port r → Port r k d
  | .reg i => isa (.reg i)
  | .stamp => .clock .stamp
  | .maxBurst => .clock .maxBurst
  | .step q => .burst q
  | .guard q => .guard q
  | .high => .high

/-- Fixed control of the outer instruction loop. Each callback carries the program
continuation that it will resume, independent of the RAM word size. -/
inductive Label (P : TeamOpcode.Program p r k a) (Q : Type) (m g : ℕ) where
  | clock (sign : Option Bool) (q : TeamLocalClock.Loop.Label P)
  | memory (sign : Option Bool) (pc : Fin p) (op : TeamMemoryCallback.Op r) (q : TeamMemoryCallback.Label k op)
  | burst (sign : Option Bool) (routine : Fin a) (addr len : Fin r) (pc : Fin p) (q : TeamBurstCallback.State addr len)
  | privateCall (sign : Option Bool) (routine : Fin a) (pc : Fin p) (q : TeamPrivateCompiler.Control Q m g)
  | reset (sign : Option Bool) (pc : Fin p) (q : (SliceArithmetic.CallClear.clear
      (Port.clock .stamp : Port r k (m*g))).State)
  | close (sign : Option Bool) (live : Option (Fin p))
  | reject

noncomputable instance (P : TeamOpcode.Program p r k a) [Fintype Q] : Fintype (Label P Q m g) := derive_fintype% _

abbrev clearStamp := SliceArithmetic.CallClear.clear (Port.clock .stamp : Port r k (m*g))

/-- Resume the next instruction after clearing the temporary first-probe timestamp. -/
def resume {P : TeamOpcode.Program p r k a} (sign : Option Bool) (pc : Fin p) : Label P Q m g :=
  .reset sign pc clearStamp.body.entry

def callback {P : TeamOpcode.Program p r k a} (sg : Option Bool) :
    TeamOpcode.Exit p r a → StackOp (Port r k (m*g)) (Label P Q m g)
  | .sign b next => .goto (resume (times sg (some b)) next)
  | .call j addr len next => .goto (.burst sg j addr len next (TeamBurstCallback.start addr len))
  | .native (.next pc) => .goto (resume sg pc)
  | .native (.choose yes no) => .choose (resume sg no) (resume sg yes)
  | .native (.read dst addr pc) => .goto (.memory sg pc (.load dst addr) (TeamMemoryCallback.entry _))
  | .native (.write addr src pc) => .goto (.memory sg pc (.store addr src) (TeamMemoryCallback.entry _))
  | .native .accept => .goto (.close sg none)
  | .native .reject | .native (.returnState _) => .goto .reject

/-- One fixed finite signed validator for arbitrary admitted opcodes and native private
subroutines. Its internal clock and memory instructions operate on the same named stacks. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    StackCode (Port r k (m*g)) (Label P Q m g)
  | .clock sg (.exit out) => match out with
    | .accepted => .goto (.close sg none)
    | .handoff pc => .goto (.close sg (some pc))
    | .reject => .goto .reject
    | .callback out => callback sg out
  | .clock sg q => (TeamLocalClock.Loop.rows P q).rename Port.clock (.clock sg)
  | .memory sg pc _ .done => .goto (resume sg pc)
  | .memory sg pc op q => (TeamMemoryCallback.code op q).rename TeamSite.memory (.memory sg pc op)
  | .burst sg j addr len pc q => TeamBurstCallback.rows addr len burstPort (.burst sg j addr len pc)
      (.privateCall sg j pc (.load .start)) q
  | .privateCall sg _ pc (.result out) => .goto (resume (times sg out) pc)
  | .privateCall sg j pc q => ((lib j).rows q).rename id (.privateCall sg j pc)
  | .reset sg pc q => (clearStamp.body.code q).rename id (fun next => next.elim (.clock sg (.enter pc)) (.reset sg pc))
  | .close sg _ => .halt sg.isSome
  | .reject => .halt false

end TeamSite.Loop

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEvents
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteEvents

open VPVNP RAMTape BurstRAM TeamSiteChoices TeamPrivateTape

variable {Q Γ : Type} {w p r a m g d : ℕ}

/-- Whether a finite list is the initial segment consumed from the given supply. -/
def Prefix (s : Supply) (bs : List Bool) : Prop := takeBits s bs.length = bs

@[simp] theorem prefix_cons_iff (s : Supply) (b : Bool) (bs : List Bool) :
    Prefix s (b::bs) ↔ s 0 = b ∧ Prefix (drop s 1) bs := by
  simp only [Prefix, List.length_cons, prefix_succ, List.cons.injEq]

/-- Decode one fixed-width word in the actual order of the nondeterministic rows. -/
def readWord (w : ℕ) (s : Supply) : Word w :=
  ⟨TapeWord.value (takeBits s w).reverse, by
    simpa only [List.length_reverse, prefix_length] using TapeWord.value_lt (takeBits s w).reverse⟩

@[simp] theorem readWord_bits (s : Supply) :
    (wordBits (readWord w s)).reverse = takeBits s w := by
  have eq : wordBits (readWord w s) = (takeBits s w).reverse := TapeWord.eq_of_length_value
    (by simp) (TapeWord.value_wordBits _)
  simp [eq]

/-- Decode a consecutive sequence of probe guesses, including the empty sequence. -/
def readWords (w : ℕ) : ℕ → Supply → List (Word w)
  | 0, _ => []
  | q+1, s => readWord w s :: readWords w q (drop s w)

@[simp] theorem readWords_length (s : Supply) (q : ℕ) : (readWords w q s).length = q := by
  induction q generalizing s <;> simp [readWords, *]

/-- Run a private table on a supply, collecting only the bits at actual choice rows. -/
def readPrivate (P : Table Q d) : ℕ → Q → (Fin d → Track) → Supply →
    Option (List Bool × Option Bool × (Fin d → Track))
  | 0, _, _, _ => none
  | fuel+1, q, t, s => match P q (heads t) with
    | .halt accept neg => some ([], if accept then some neg else none, t)
    | .one c => readPrivate P fuel c.next (c.apply t) s
    | .two l r =>
      let b := s 0
      let c := if b then r else l
      (readPrivate P fuel c.next (c.apply t) (drop s 1)).map (fun z => (b :: z.1, z.2))

/-- The native signed macros appearing in the instruction model. -/
noncomputable def macros (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ) : TeamOpcode.Macros w a :=
  fun j => (lib j).eval fuel

/-- Instruction-level branch prefix after reading every guessed word. -/
noncomputable def branches (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (out : TeamOpcode.Exit p r a) (vs : List (Word w)) (s : Supply) : Option (List Bool) :=
  match out with
  | .native (.choose ..) => some [s 0]
  | .call j .. =>
    let M := lib j
    (readPrivate (trackTable M.alphabet M.table) fuel M.start (M.initial vs) s).map Prod.fst
  | _ => some []

/-- Number of old-word guesses required by a fetched action. -/
def probes : TeamTranscript.Action (Word w) → ℕ
  | .ordinary none => 0
  | .ordinary (some _) => 1
  | .burst _ q => q

/-- A generated event and its successor architectural state. -/
structure Next (w p r : ℕ) where
  /-- Full external action, claimed previous words, native choices and returned sign. -/
  event : TeamRAM.Event w
  /-- Architectural continuation selected by this instruction. -/
  state : TeamOpcode.State w p r

/-- Concatenate the processor's word-guess choices and the instruction's native choices. -/
def Next.bits (z : Next w p r) := TeamBurstProbe.choices z.event.old ++ z.event.choices

/-- Decode the actual signed RAM event on a branch supply. The cap and address range
are checked before any guess. Native halts and invalid instructions have no event. -/
noncomputable def generate (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply) : Option (Next w p r) := do
  let i := out.action (macros lib fuel) bank
  let act ← i.action
  guard (act.extra ≤ cap)
  let vs := readWords w (probes act) s
  let bs ← branches lib fuel out vs (drop s (probes act * w))
  let (next, sign) ← i.advance bs vs
  return ⟨⟨act, vs, bs, sign⟩, next⟩

end TeamSiteEvents

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortStages
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStages

open BurstRAM RAMSort RAMLayout RAMBoundary

/-- Registers for the phase and stride scheduler together with the registers used by each
sorting layer. -/
abbrev Port := SortSchedule.Port SortOneStage.Port

/-- Run the finite bitonic sorting schedule with the physical single-layer routine at every
stage. -/
def program : FiniteRoutine Port := SortSchedule.program SortOneStage.layer

variable {h d H w : ℕ}

/-- State between stages, with the actual remaining incident stream. -/
def data (v : Word d) (x : SortReplay.State h w) (stream : List Bool) : Stacks SortOneStage.Port :=
  SortOneStage.data v w h x.1 stream x.2

/-- Fold the site replay update over all bitonic stages on the combined row and site address
bits. -/
def result (raw : ℕ → Bool) (v : Word d) (x : SortReplay.State h w) : SortReplay.State h w :=
  (phases (h+d) (h+d) le_rfl).foldl (SortReplay.update raw v) x

end RAMTape.SortStages

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSitePostBank
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMBoundary Boundary

/-- Additional post-pass ports for the previous boundary record, sent boundary record, and
unary address width. -/
inductive Extra where | previous | sent | addressWidth deriving DecidableEq
instance : Fintype Extra := derive_fintype% _
/-- Combined bank for the sorting stages and the boundary-record checks. -/
abbrev Port := SortStages.Port ⊕ Extra

/-- Extend a sorting bank with serialized predecessor and sent records and the unary address
width. -/
def bank {w : ℕ} (d : ℕ) (prev sent : RawSlot w) (s : Stacks SortStages.Port) : Stacks Port :=
  Sum.elim s fun
    | .previous => recordBytes prev
    | .sent => recordBytes sent
    | .addressWidth => List.replicate d true

def row (p : SortRow.Port) : Port := .inl (.inr (.inl (.inl (.inl p))))

/-- Port carrying the serialized block currently being sorted or checked. -/
def blockPort := row .current
/-- Unary word-width port shared by the sorting row and boundary scanner. -/
def widthPort := row .width
/-- Port holding the unary number of slots in the local sorting block. -/
def slotsPort : Port := .inl (.inr (.inr ()))
/-- Port collecting the validity flags produced during sorting. -/
def flagPort := row .flags
/-- Port holding the site address bits for the sorting pass. -/
def addressPort : Port := .inl (.inr (.inl (.inl (.inr .site))))
/-- Port carrying the remaining incident bits to the sorting row’s receive stream. -/
def incidentPort := row .crossReceive
/-- Unary site address width retained for initializing the sorting schedule. -/
def addressWidthPort : Port := .inr .addressWidth
/-- Port containing the serialized incoming predecessor record. -/
def previousPort : Port := .inr .previous
/-- Port containing the serialized record sent at the outgoing boundary. -/
def sentPort : Port := .inr .sent

/-- Connect the final boundary scanner to the sorted block, endpoint records, word width, saved
bits, and slot count. -/
def boundaryPorts : Boundary.Port → Port
  | .block => blockPort
  | .previous => previousPort
  | .sent => sentPort
  | .width => widthPort
  | .widthBack => row .widthBack
  | .saved => row .saved
  | .slots => slotsPort

def scanTmp := row .lookup

/-- Run the final site-boundary decision and check the flags collected during sorting. -/
def terminal : FiniteRoutine Port := SiteTerminal.routine boundaryPorts addressPort scanTmp flagPort

variable {w h d : ℕ}

/-- Sorting and boundary bank at the initial schedule position, with the full incident tail
available. -/
def initialBank (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :=
  bank d prev sent (SortSchedule.bank (SortStages.data v x tail) (h+d) 0 0)

/-- Sorting and boundary bank at the final schedule position, with the incident tail exhausted. -/
def finalBank (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) :=
  bank d prev sent (SortSchedule.bank (SortStages.data v x []) 0 (h+d) 0)

end RAMTape.SitePost

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSitePostStartup
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMBoundary RAMSerialization RAMLayout Boundary

/-- Unary row-width counter holding the ceiling binary logarithm of the slot count. -/
def rowWidthPort : Port := .inl (.inr (.inl (.inr .width)))
/-- Unary count initialized to the sorting row width plus the site address width for the
schedule. -/
def remainingPort : Port := .inl (.inl .remaining)

/-- Connect sorting startup to the retained address width and slot count, its scratch ports,
and the two new scheduler counters. -/
def preparePorts : SortStartup.Port → Port
  | .address => addressWidthPort
  | .slots => slotsPort
  | .copy => .inl (.inl .phase)
  | .tmp => .inl (.inl .tmp)
  | .rowWidth => rowWidthPort
  | .remaining => remainingPort

/-- Initialize the local sorting scheduler and row-width counter on the physical post-pass
bank. -/
def prepare : FiniteRoutine Port := SortStartup.routine.onPorts preparePorts

variable {d h w : ℕ}

/-- Stack bank before initialization, immediately after the record block
has been closed and the two successor fields have been extracted. -/
def prestate (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) : Stacks Port :=
  Function.update (Function.update (initialBank v prev sent x tail) rowWidthPort []) remainingPort []

/-- An untyped view of the call-to-sort handoff, for installing these ports
into the surrounding processor. The other stacks start empty. -/
def rawBank (d w slots : ℕ) (address block tail flags prev sent : List Bool) : Stacks Port
  | .inl (.inr (.inl (.inl (.inl .current)))) => block
  | .inl (.inr (.inl (.inl (.inl .crossReceive)))) => tail
  | .inl (.inr (.inl (.inl (.inl .flags)))) => flags
  | .inl (.inr (.inl (.inl (.inl .width)))) => List.replicate w true
  | .inl (.inr (.inl (.inl (.inr .site)))) => address
  | .inl (.inr (.inr ())) => List.replicate slots true
  | .inr .previous => prev
  | .inr .sent => sent
  | .inr .addressWidth => List.replicate d true
  | _ => []

/-- The sorter shares the predecessor and successor record ports with
the terminal scan through the surrounding bank. -/
def prepareSort : FiniteRoutine Port := prepare.followedBy (SortStages.program.onPorts Sum.inl)

open RAMSort

end RAMTape.SitePost

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Model

open VPVNP BurstRAM RAMTape.PublicExprMachine Filter

variable {w p r k m : ℕ} {S R : Type*}

/-- Relabel only the continuing register state. Read addresses, intervals, private
choice identities, terminal signs and branch slots are preserved literally. -/
def mapControl (f : S → R) : TeamRAM.Instr w S → TeamRAM.Instr w R
  | .accept => .accept
  | .reject => .reject
  | .localStep next sign => .localStep (f next) sign
  | .choose next => .choose (f ∘ next)
  | .load a next => .load a (f ∘ next)
  | .store a v next => .store a v (f next)
  | .call a n run next => .call a n run (f next)

/-- The local memory actions are invariant under control relabeling. -/
theorem action_mapControl (f : S → R) (i : TeamRAM.Instr w S) :
    (mapControl f i).action = i.action := by cases i <;> rfl

/-- Successful private or ordinary continuations retain the same output sign. -/
theorem advance_mapControl (f : S → R) (i : TeamRAM.Instr w S) (bs : List Bool) (vs : List (Word w)) :
    (mapControl f i).advance bs vs = (i.advance bs vs).map (fun z => (f z.1,z.2)) := by
  cases i with
  | accept | reject => rfl
  | localStep next sign => cases bs <;> cases vs <;> rfl
  | choose next =>
    cases bs with
    | nil => rfl
    | cons b tail => cases tail <;> cases vs <;> rfl
  | load a next | store a _ next =>
    cases bs <;> cases vs with
    | nil => rfl
    | cons v tail => cases tail <;> rfl
  | call a n run next =>
    simp only [mapControl, TeamRAM.Instr.advance]
    split <;> simp [Option.map_map, Function.comp_def]

/-- Encode the fixed PC label and retain all architectural register words. -/
def encode (s : TeamOpcode.State w p r) : TeamTapeHandoff.Control w r := ⟨packed w s.pc.val, s.reg⟩

/-- The actual full-word fetch, using the physical finite-PC decoder before accessing the table. -/
def wordFetch (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m)
    (s : TeamTapeHandoff.Control w r) : TeamRAM.Instr w (TeamTapeHandoff.Control w r) :=
  match TeamLocalClockPC.lookup p s.pc.val with
  | .live pc => mapControl encode (P.fetch pub macros ⟨pc, s.regs⟩)
  | .accepted | .reject => .reject

/-- Every fixed table label has the same fetched instruction in the word-sized model. -/
theorem fetch_encode (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m)
    (fits : p ≤ 2^w) (s : TeamOpcode.State w p r) :
    wordFetch P pub macros (encode s) = mapControl encode (P.fetch pub macros s) := by
  rw [wordFetch, encode, TeamLocalClockPC.lookup_packed _ fits]

end TeamLocalClock.Model

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockFinish
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Finish

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k : ℕ}

/-- Only these three extra bit stacks are needed outside the shared loop bank. -/
inductive Port (r k : ℕ) where
  | clock (u : TeamLocalClock.Port r k)
  | payload | candidate | tmp
  deriving DecidableEq, Fintype

/-- The terminal outcome or the retained program-counter label for a live handoff. -/
inductive Mode (p : ℕ) where
  | accepted | live (pc : Fin p)
  deriving Fintype

/-- The bit for the physical outgoing register frame. -/
def Mode.halted : Mode p → Bool
  | .accepted => true
  | .live _ => false

/-- Integer literal to be staged into the PC/zero word workspace. -/
def Mode.pcValue : Mode p → ℕ
  | .accepted => 0
  | .live pc => pc.val

/-- Exact typed frame read from the current architectural registers and cumulative time. -/
def frame (mode : Mode p) (regs : Fin r → Word w) (elapsed : Word w) : Frame w r :=
  match mode with
  | .accepted => .accepted elapsed
  | .live pc => .live (packed w pc.val) regs elapsed

/-- Fixed layout for arbitrary actual candidate bits and an in-progress encoded payload. -/
def bank (core : Stacks (TeamLocalClock.Port r k)) (payload candidate : List Bool) : Stacks (Port r k)
  | .clock u => core u
  | .payload => payload
  | .candidate => candidate
  | .tmp => []

def sources (mode : Mode p) : List (TeamLocalClock.Port r k) :=
  .meter (.reg 5) :: (List.ofFn fun j : Fin r => if mode.halted then .meter (.reg 5) else .isa (.reg j)) ++
    [.meter (.reg 2)]

def copyFields : List (TeamLocalClock.Port r k) → FiniteRoutine (Port r k)
  | [] => .ret
  | x :: xs => (copyFields xs).followedBy (SuccessorFields.prependCopy (.clock x) .payload .tmp)

def literal (n : ℕ) : FiniteRoutine (Port r k) :=
  ((ISA.loadLiteral n (5 : Fin 6)).onPorts TeamLocalClock.Port.meter).onPorts Port.clock

/-- The physical serializer stages the actual PC literal and clears its workspace before
return. For a halt its all-zero PC word also supplies every canonical zero register. -/
def serialize (mode : Mode p) : FiniteRoutine (Port r k) :=
  (((literal mode.pcValue).followedBy (copyFields (sources mode))).followedBy
    (.ofRoutine (Routine.push .payload mode.halted))).followedBy (literal 0)

/-- The fixed sender controller compares the computed physical frame against the
shared candidate, or directly tests the final halt on the last processor. -/
inductive Label (p r k : ℕ) where
  | enter (mode : Mode p) (last : Bool)
  | write (mode : Mode p) (q : (serialize (r := r) (k := k) mode).State)
  | compare (q : CompareState)
  | done (ok : Bool)
  deriving Fintype

def cmpPorts : Bool → Port r k
  | false => .payload
  | true => .candidate

def cmpLabel : CompareState → Label p r k
  | .done ok => .done ok
  | q => .compare q

/-- The sender and last-processor controls have no nondeterministic rows. -/
def rows : StackCode (Port r k) (Label p r k)
  | .enter mode last => .goto (if last then .done mode.halted else .write mode (serialize mode).body.entry)
  | .write mode q => ((serialize mode).body.code q).rename id (fun next => next.elim (.compare (.left true)) (.write mode))
  | .compare q => (compareCode q).rename cmpPorts cmpLabel
  | .done ok => .halt ok

end TeamLocalClock.Finish

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockStartup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine
open TeamLocalClockPC (Outcome)

variable {p r k w : ℕ}

/-- Fixed entry labels for processor zero, the incident decoder, PC lookup and clock guard. -/
inductive State (p r : ℕ) where
  | first (pc : Fin p) | decode (q : (Codec.decode r).State)
  | lookup (q : TeamLocalClockPC.State p) | clock (pc : Fin p) (q : StartupState)
  | haltClock (q : SuccessorCap.State) | done (result : Outcome p)
  deriving Fintype

def afterDecode : Option (Codec.decode r).State → State p r
  | some q => .decode q
  | none => .lookup .status

def afterLookup : TeamLocalClockPC.State p → State p r
  | .done (.live pc) => .clock pc (.scan (.left true))
  | .done .accepted => .haltClock (.left true)
  | .done .reject => .done .reject
  | q => .lookup q

def afterClock (pc : Fin p) : StartupState → State p r
  | .done ok => .done (if ok then .live pc else .reject)
  | q => .clock pc q

abbrev pcPorts : TeamLocalClockPC.Port → Port r k :=
  codecPorts ∘ TeamLocalClockPC.framePorts

abbrev meterPorts : ISA.Port 6 0 → Port r k := Port.clock ∘ TeamLocalClock.Port.meter

def haltPorts : TapeWord.ScanPort → Port r k
  | .left => meterPorts (.reg 2)
  | .right => meterPorts (.reg 1)
  | .tmp => meterPorts (.work 0)
  | .out => meterPorts (.work 1)

def afterHaltClock : SuccessorCap.State → State p r
  | .done ok => .done (if ok then .accepted else .reject)
  | q => .haltClock q

/-- The fixed control for starting a processor. Runtime width, clock budgets and the incoming
PC do not enter its instruction table. The outgoing terminal is available to a caller. -/
def code (p r k : ℕ) : StackCode (Port r k) (State p r)
  | .first pc => .goto (.done (.live pc))
  | .decode q => ((Codec.decode r).body.code q).rename codecPorts afterDecode
  | .lookup q => (TeamLocalClockPC.code p q).rename pcPorts afterLookup
  | .clock pc q => (startupCode q).rename meterPorts (afterClock pc)
  | .haltClock q => (SuccessorCap.code q).rename haltPorts afterHaltClock
  | .done .reject => .halt false
  | .done _ => .halt true

/-- Start of the noninitial processor's incident-message decoder. -/
def entry (p r : ℕ) : State p r := .decode (Codec.decode r).body.entry

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockStartupExact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine
open TeamLocalClockPC (Outcome)

variable {p r k w : ℕ}

/-- Terminal dispatch outcome for the local predecessor's actual frame. -/
def result (p : ℕ) (f : Frame w r) (limit : Word w) : Outcome p :=
  if f.elapsed ≤ limit then
    match f with
    | .live pc _ _ => TeamLocalClockPC.lookup p pc.val
    | .accepted _ => .accepted
  else .reject

/-- Only a valid, continuing instruction table entry consumes the startup subtraction. -/
def remaining (p : ℕ) (f : Frame w r) (limit : Word w) : Word w :=
  match f with
  | .live pc _ t => if pc.val < p ∧ t ≤ limit then packed w (limit.val - t.val) else limit
  | .accepted _ => limit

/-- One width-quadratic clock for all startup branches of a fixed register count. -/
def budget (r w : ℕ) : ℕ := (8 * r + 200) * (w + 1) ^ 2

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackListMapIdx
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {α β γ : Type}
lemma map_range_getD_index (xs : List β) (d : β) (f : ℕ→β→γ) :
    (List.range xs.length).map (fun i=>f i ((xs.drop i).headD d))=xs.mapIdx f:=by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i<xs.length:=by simpa using h1
    simp only [List.getElem_map,List.getElem_range,List.getElem_mapIdx]
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
namespace Procedure
variable {ea : α→List Bool} {eb : β→List Bool} {ec : γ→List Bool} {f : α→ℕ→β→γ}
noncomputable def listMapIdxWith (d : β) (e : γ)
    (p : Procedure (prodCode ea (prodCode Nat.bits eb)) ec (fun x=>f x.1 x.2.1 x.2.2)) :
    Procedure (prodCode ea (listCode eb)) (listCode ec) (fun x=>x.2.mapIdx (f x.1)):=by
  let i:=unaryToBits.comp (first unaryCode (prodCode ea (listCode eb)))
  let env:=second unaryCode (prodCode ea (listCode eb))
  let a:=(first ea (listCode eb)).comp env
  let xs:=(second ea (listCode eb)).comp env
  let get:=(listGet eb d).comp (i.pair xs)
  let step:=p.comp (a.pair (i.pair get))
  let len:=(NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb))
  exact ((tabulate (f:=fun (env : α×List β) i=>f env.1 i ((env.2.drop i).headD d)) e step).comp
    (len.pair (identity (prodCode ea (listCode eb))))).congrFun (by
      intro x;exact map_range_getD_index x.2 d (f x.1))
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackListMapWith
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {α β γ : Type}
lemma map_range_getD (xs : List β) (d : β) (f : β→γ) :
    (List.range xs.length).map (fun i=>f ((xs.drop i).headD d))=xs.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map,List.getElem_range]
    have hi : i<xs.length:=by simpa using h1
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
namespace Procedure
variable {ea : α→List Bool} {eb : β→List Bool} {ec : γ→List Bool} {f : α→β→γ}
noncomputable def listMapWith (d : β) (e : γ)
    (p : Procedure (prodCode ea eb) ec (fun x=>f x.1 x.2)) :
    Procedure (prodCode ea (listCode eb)) (listCode ec) (fun x=>x.2.map (f x.1)) := by
  let i:=unaryToBits.comp (first unaryCode (prodCode ea (listCode eb)))
  let env:=second unaryCode (prodCode ea (listCode eb))
  let a:=(first ea (listCode eb)).comp env
  let xs:=(second ea (listCode eb)).comp env
  let get:=(listGet eb d).comp (i.pair xs)
  let step:=p.comp (a.pair get)
  let len:=(NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb))
  exact ((tabulate (f:=fun (env : α×List β) i=>f env.1 ((env.2.drop i).headD d)) e step).comp (len.pair (identity (prodCode ea (listCode eb))))).congrFun (by
    intro x;exact map_range_getD x.2 d (f x.1))
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.BorderVNP.CellEmitRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}

/-- Tabulate a word-valued function at all smaller indices and concatenate the results. -/
noncomputable def flatRange {n : α → ℕ} {f : α → ℕ → List Bool}
    (hn : Procedure ea unaryCode n) (hf : Procedure (prodCode ea Nat.bits) id (fun x => f x.1 x.2)) :
    Procedure ea id (fun x => (List.range (n x)).flatMap (f x)) := by
  let i := Procedure.first unaryCode ea
  let env := Procedure.second unaryCode ea
  let step := hf.comp (env.pair (Procedure.unaryToBits.comp i))
  let items := (Procedure.tabulate (f := f) [] step).comp (hn.pair (Procedure.identity ea))
  exact (Procedure.listJoinWords.comp items).congrFun (fun _ => List.flatMap_def.symm)

/-- Generate a word for each entry of a named data list, then concatenate. -/
noncomputable def flatMapList (b : β) {items : α → List β} {f : α → β → List Bool}
    (hl : Procedure ea (listCode eb) items)
    (hf : Procedure (prodCode ea eb) id (fun x => f x.1 x.2)) :
    Procedure ea id (fun x => (items x).flatMap (f x)) := by
  let q := (Procedure.listMapWith b [] hf).comp ((Procedure.identity ea).pair hl)
  exact (Procedure.listJoinWords.comp q).congrFun (fun _ => List.flatMap_def.symm)

/-- Use each entry's zero-based binary index together with the original list data. -/
noncomputable def flatMapIdxList (b : β) {items : α → List β} {f : α → ℕ → β → List Bool}
    (hl : Procedure ea (listCode eb) items)
    (hf : Procedure (prodCode ea (prodCode Nat.bits eb)) id (fun x => f x.1 x.2.1 x.2.2)) :
    Procedure ea id (fun x => ((items x).mapIdx (f x)).flatten) :=
  Procedure.listJoinWords.comp ((Procedure.listMapIdxWith b [] hf).comp ((Procedure.identity ea).pair hl))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteMeter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine

variable {w p r k a : ℕ}

/-- The processor's remaining block, remaining global ticks, elapsed ticks and burst cap. -/
structure Window (w : ℕ) where
  /-- Ticks still available at this processor. -/
  block : Word w
  /-- Ticks still available globally. -/
  global : Word w
  /-- Time of the last logical instruction. -/
  elapsed : Word w
  /-- Maximum private burst length. -/
  cap : Word w

/-- The current cumulative logical cap fits the timestamp word. -/
def Window.Safe (c : Window w) : Prop := c.elapsed.val+c.global.val < 2^w

/-- The current instruction and all its probes fit both countdowns. -/
def Window.Fits (c : Window w) (q : ℕ) : Prop := 1+q ≤ c.block.val ∧ 1+q ≤ c.global.val

/-- Update the countdowns and timestamp after an entire admitted instruction. -/
def Window.charge (c : Window w) (q : ℕ) : Window w :=
  ⟨packed w (c.block.val-(1+q)), packed w (c.global.val-(1+q)), packed w (c.elapsed.val+(1+q)), c.cap⟩

/-- Exact integer values of the physically stored words after an admitted charge. -/
theorem Window.charged_values (c : Window w) (q : ℕ) (safe : c.Safe) (fits : c.Fits q) :
    (c.charge q).block.val = c.block.val-(1+q) ∧
    (c.charge q).global.val = c.global.val-(1+q) ∧
    (c.charge q).elapsed.val = c.elapsed.val+(1+q) ∧ (c.charge q).Safe := by
  obtain ⟨hb,hg⟩ := fits
  change c.elapsed.val+c.global.val < 2^w at safe
  have b := c.block.isLt
  have t : c.elapsed.val+(1+q) < 2^w := by omega
  simp only [charge, Safe, packed, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : c.block.val-(1+q) < 2^w),
    Nat.mod_eq_of_lt (by omega : c.global.val-(1+q) < 2^w), Nat.mod_eq_of_lt t, true_and]
  omega

/-- The first timestamp of a successful ordinary or private call. -/
def Window.first (c : Window w) : Word w := packed w (c.elapsed.val+1)

/-- The actual clock and register bank between instructions. -/
def Window.bank (c : Window w) (pub : Fin k → Word w) (s : TeamOpcode.State w p r) :=
  TeamLocalClock.bank pub s c.block c.global c.elapsed c.cap

/-- The staged register, clock and timestamp bank during a typed callback. -/
def Window.callbackBank (c : Window w) (pub : Fin k → Word w) (reg : Fin r → Word w)
    (tick : Word w) : Stacks (TeamLocalClock.Port r k) :=
  TeamLocalClock.banks pub (p := 1) ⟨0,0,reg,[]⟩ (chargeRegisters c.block c.global c.elapsed 0)
    c.cap (wordBits tick)

/-- The extra charge read before the instruction alters any register. -/
def opcodeBurst (P : TeamOpcode.Program p r k a) (s : TeamOpcode.State w p r) : Word w :=
  match P.tag s.pc with
  | .call _ _ len _ | .callReg _ _ len _ => s.reg len
  | _ => 0

theorem native_extra {cb : ISA.Callback p r} (s : PrivateRAM.LogConfig w p r)
    {act : TeamTranscript.Action (Word w)}
    (h : (TeamOpcode.nativeAction (cb.action s)).action = some act) : act.extra = 0 := by
  cases cb <;> simp only [ISA.Callback.action, TeamOpcode.nativeAction, TeamRAM.Instr.action,
    Option.some.injEq, reduceCtorEq] at h <;> subst_vars <;> rfl

/-- Each successful action charges the same burst length in the finite ISA and the
abstract native RAM, including zero-length private calls. -/
theorem opcodeBurst_eq (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (act : TeamTranscript.Action (Word w))
    (ha : (P.fetch pub lib s).action = some act) : (opcodeBurst P s).val = act.extra := by
  rw [← TeamOpcode.prepare_action] at ha
  cases tag : P.tag s.pc with
  | sign b next =>
    simp only [TeamOpcode.prepare, tag, TeamOpcode.Exit.action, TeamRAM.Instr.action, Option.some.injEq] at ha
    subst act; simp [opcodeBurst, tag, TeamTranscript.Action.extra]
  | native =>
    simp only [TeamOpcode.prepare, tag] at ha
    split at ha
    · simpa [opcodeBurst, tag] using (native_extra _ ha).symm
    · simp [TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action, TeamRAM.Instr.action] at ha
  | call j addr len next =>
    simp only [TeamOpcode.prepare, tag, TeamOpcode.Exit.action, TeamRAM.Instr.action] at ha
    split at ha
    · cases ha; simp [opcodeBurst, tag, TeamTranscript.Action.extra, TeamOpcode.State.logged]
    · contradiction

  | callReg idReg addr len next =>
    cases hs : TeamOpcodeSelect.select a (s.reg idReg).val with
    | none => simp [TeamOpcode.prepare, tag, hs, TeamOpcode.selectedExit, TeamOpcode.Exit.action,
        TeamOpcode.nativeAction, ISA.Callback.action, TeamRAM.Instr.action] at ha
    | some j =>
      simp only [TeamOpcode.prepare, tag, hs, TeamOpcode.selectedExit, Option.elim_some,
        TeamOpcode.Exit.action, TeamRAM.Instr.action] at ha
      split at ha
      · cases ha; simp [opcodeBurst, tag, TeamTranscript.Action.extra, TeamOpcode.State.logged]
      · contradiction

/-- The unclocked accept instruction is exactly the kind intercepted by the physical
loop before it spends a tick. -/
theorem accept_iff (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) :
    P.fetch pub lib s = .accept ↔ TeamLocalClock.Loop.kind P s.pc = .accept := by
  rw [← TeamOpcode.prepare_action]
  cases tag : P.tag s.pc with
  | sign | call => simp [TeamOpcode.prepare, tag, TeamOpcode.Exit.action, TeamLocalClock.Loop.kind]
  | callReg idReg addr len next =>
    cases hs : TeamOpcodeSelect.select a (s.reg idReg).val <;>
      simp [TeamOpcode.prepare,tag,hs,TeamOpcode.selectedExit,TeamOpcode.Exit.action,
        TeamLocalClock.Loop.kind,TeamOpcode.nativeAction,ISA.Callback.action]
  | native =>
    simp only [TeamOpcode.prepare, tag, TeamLocalClock.Loop.kind]
    split
    · cases hi : P.base.code s.pc <;>
        simp [ISA.exitFor, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action]
    · rename_i disabled
      cases hi : P.base.code s.pc <;> simp [TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action]
      simp [hi, TeamOpcode.enabled, TeamOpcode.permitted, TeamOpcode.divisor] at disabled

/-- On a valid memory action below the private cap, the clock always executes its
normal local/global countdown guard with precisely the logical extra. -/
theorem result_action (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (c : Window w)
    (act : TeamTranscript.Action (Word w)) (ha : (P.fetch pub lib s).action = some act) (bound : act.extra ≤ c.cap.val) :
    TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap =
      TeamLocalClock.Loop.afterGuard P pub s c.block c.global c.elapsed (opcodeBurst P s) c.cap := by
  have hb : opcodeBurst P s ≤ c.cap := by
    change (opcodeBurst P s).val ≤ c.cap.val
    rwa [opcodeBurst_eq P pub lib s act ha]
  cases tag : P.tag s.pc with
  | sign => simp [TeamLocalClock.Loop.result, TeamLocalClock.Loop.kind, tag, opcodeBurst]
  | call j addr len next | callReg j addr len next =>
    have hq : s.reg len ≤ c.cap := by simpa [opcodeBurst, tag] using hb
    simp [TeamLocalClock.Loop.result, TeamLocalClock.Loop.kind, tag, opcodeBurst, hq]
  | native =>
    rw [← TeamOpcode.prepare_action] at ha
    cases hi : P.base.code s.pc <;>
      simp [TeamLocalClock.Loop.result, TeamLocalClock.Loop.kind, tag, hi, opcodeBurst]
    all_goals simp [TeamOpcode.prepare, TeamOpcode.enabled, TeamOpcode.permitted, TeamOpcode.divisor,
          ISA.exitFor, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action, tag, hi, TeamRAM.Instr.action] at ha

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteChunk
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamRAM TeamTapeHandoff

variable {w p r : ℕ}

/-- Each physical instruction reads its guessed old words first, followed by its
own RAM or private choices. -/
def eventBits (e : Event w) : List Bool := TeamBurstProbe.choices e.old ++ e.choices

/-- Complete choice spelling of one local block, with empty deterministic events included. -/
def chunkBits (es : List (Event w)) : List Bool := es.flatMap eventBits

/-- Finite control spelling of each native sign. -/
def signBit : Sign → Option Bool
  | .zero => none
  | .plus => some false
  | .minus => some true

@[simp] theorem signBit_value (s : Sign) : TeamPrivateCall.sign (signBit s) = s := by cases s <;> rfl

/-- Accumulate the local instruction weights in physical finite control. -/
def chunkSign (sg : Option Bool) (es : List (Event w)) : Option Bool :=
  es.foldl (fun s e => Loop.times s (signBit e.sign)) sg

/-- The actual sign accumulator returns the product of all native event weights,
including a private call returning zero. -/
theorem chunkSign_value (sg : Option Bool) (es : List (Event w)) :
    (TeamPrivateCall.sign (chunkSign sg es)).value =
      (TeamPrivateCall.sign sg).value * (es.map (fun e => e.sign.value)).prod := by
  induction es generalizing sg with
  | nil => simp [chunkSign]
  | cons e es ih =>
    change (TeamPrivateCall.sign (chunkSign (Loop.times sg (signBit e.sign)) es)).value = _
    simp [ih, Loop.value_times, mul_assoc]

/-- A finite sequence of locally executed signed instructions inside one guarded
block. The countdown and burst bound are checked on every transition. -/
inductive Chunk (P : TeamOpcode.State w p r → Instr w (TeamOpcode.State w p r)) :
    TeamOpcode.State w p r → Window w → List (Event w) → TeamOpcode.State w p r → Window w → Prop
  | nil (s c) : Chunk P s c [] s c
  | cons {s c e next es last fin} (action : (P s).action = some e.action)
      (advance : (P s).advance e.choices e.old = some (next,e.sign))
      (fits : c.Fits e.action.extra) (cap : e.action.extra ≤ c.cap.val)
      (rest : Chunk P next (c.charge e.action.extra) es last fin) :
      Chunk P s c (e::es) last fin

variable {P : TeamOpcode.State w p r → Instr w (TeamOpcode.State w p r)}
variable {s next last : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)}

/-- A guarded segment can be followed by any locally valid accepting continuation. -/
theorem Chunk.append_local (h : Chunk P s c es last fin) {tail : List (Event w)}
    (rest : Local P last tail) : Local P s (es++tail) := by
  induction h with
  | nil => exact rest
  | cons action advance _ _ _ ih => exact ⟨action,_,advance,ih rest⟩

/-- Every processor segment has the same integer clock and countdowns as its summed
native charge. The cap remains the supplied read-only word. -/
theorem Chunk.clock (h : Chunk P s c es last fin) (safe : c.Safe) :
    cost es ≤ c.block.val ∧ cost es ≤ c.global.val ∧ fin.Safe ∧
      fin.block.val = c.block.val-cost es ∧ fin.global.val = c.global.val-cost es ∧
      fin.elapsed.val = c.elapsed.val+cost es ∧ fin.cap = c.cap := by
  induction h with
  | nil => simp [cost, RAMBuckets.cost, safe]
  | @cons s c e next es last fin act go fits cap tail ih =>
    obtain ⟨hb,hg,ht,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨rb,rg,rs,fb,fg,ft,fc⟩ := ih hs
    obtain ⟨lb,lg⟩ := fits
    rw [hb] at rb fb
    rw [hg] at rg fg
    rw [ht] at ft
    rw [show cost (e::es) = 1+e.action.extra+cost es from rfl]
    exact ⟨by omega, by omega, rs, by omega, by omega, by omega, fc⟩

/-- Form the maximal processor prefix of a complete locally valid path. Native
branch identities and all guessed values are preserved through the greedy split. -/
theorem chunk_of_prefix {front tail : List (Event w)}
    (valid : Local P s (front++tail)) (bound : ∀ e ∈ front, e.action.extra ≤ c.cap.val)
    (block : cost front ≤ c.block.val) (global : cost front ≤ c.global.val) (safe : c.Safe) :
    ∃ last fin, Chunk P s c front last fin ∧ Local P last tail := by
  induction front generalizing s c with
  | nil => exact ⟨s,c,.nil ..,valid⟩
  | cons e es ih =>
    obtain ⟨ha, next, hn, rest⟩ := valid
    have hcost : cost (e::es) = 1+e.action.extra+cost es := rfl
    rw [hcost] at block global
    have fits : c.Fits e.action.extra := ⟨by omega,by omega⟩
    obtain ⟨hb,hg,_,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨last, fin, run, rem⟩ := ih (s := next) (c := c.charge e.action.extra) rest
      (fun f hf => bound f (List.mem_cons_of_mem e hf)) (by rw [hb]; omega) (by rw [hg]; omega) hs
    exact ⟨last,fin,.cons ha hn fits (bound e (by simp)) run,rem⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteChunkFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamRAM
open TeamLocalClock

variable {w p r k m : ℕ}

/-- End-of-block status on a valid native continuation. -/
def chunkMode (tail : List (TeamRAM.Event w)) (s : TeamOpcode.State w p r) : Finish.Mode p :=
  if tail.isEmpty then .accepted else .live s.pc

/-- Physical pre-callback clock exit for a completed block. -/
def chunkExit (tail : List (TeamRAM.Event w)) (s : TeamOpcode.State w p r) : TeamLocalClock.Loop.Exit p r m :=
  if tail.isEmpty then .accepted else .handoff s.pc

/-- The word-sized register replay on every actual locally charged chunk returns the
encoded finite-PC state reached by the very same guessed words and branch bits. -/
theorem Chunk.word_advance {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin) (fits : p ≤ 2^w) :
    TeamTapeHandoff.advance (Model.wordFetch P pub lib) (Model.encode s) es = some (Model.encode z) := by
  induction run with
  | nil => rfl
  | cons action step budget bound rest ih =>
    simp only [TeamTapeHandoff.advance, Model.fetch_encode P pub lib fits, Model.advance_mapControl,
      step, Option.map_some, ih]

/-- Capturing the word-sized continuation transmits exactly its finite PC and registers
until the residual native path is empty, when it transmits the canonical halt. -/
theorem capture_local (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w m) (z : TeamOpcode.State w p r) (fits : p ≤ 2^w)
    (tail : List (TeamRAM.Event w)) (valid : Local (P.fetch pub lib) z tail) (elapsed : Word w) :
    capture (Model.wordFetch P pub lib) (Model.encode z) elapsed =
      Finish.frame (chunkMode tail z) z.reg elapsed := by
  rw [capture, Model.fetch_encode P pub lib fits]
  cases tail with
  | nil =>
    change P.fetch pub lib z = .accept at valid
    rw [valid]; rfl
  | cons e es =>
    have ha := valid.1
    cases h : P.fetch pub lib z <;> first | rfl | simp [h, TeamRAM.Instr.action] at ha

/-- The full-word handoff chain tests the exact outcome produced by the finite-PC
signed local execution, including the non-wrapping cumulative elapsed clock. -/
theorem Chunk.nextFrame {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es tail : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin)
    (valid : Local (P.fetch pub lib) z tail) (fits : p ≤ 2^w) (limit : Word w)
    (total : limit.val = c.elapsed.val+c.global.val) :
    TeamTapeHandoff.nextFrame (Model.wordFetch P pub lib) limit
      (.live (packed w s.pc.val) s.reg c.elapsed) es =
      some (Finish.frame (chunkMode tail z) z.reg fin.elapsed) := by
  have safe : c.Safe := by change c.elapsed.val + c.global.val < 2^w; rw [← total]; exact limit.isLt
  obtain ⟨_,hg,_,_,_,ht,_⟩ := run.clock safe
  have cap : c.elapsed.val + cost es ≤ limit.val := by omega
  have he : packed w (c.elapsed.val+cost es) = fin.elapsed := by
    apply Fin.ext
    rw [packed_val (lt_of_le_of_lt cap limit.isLt), ht]
  change (if c.elapsed.val + cost es ≤ limit.val then
    (TeamTapeHandoff.advance (Model.wordFetch P pub lib) (Model.encode s) es).map
      (fun a => capture (Model.wordFetch P pub lib) a (packed w (c.elapsed.val+cost es))) else none) = _
  simp only [cap, ite_true, run.word_advance fits, Option.map_some, he, capture_local P pub lib z fits tail valid]

/-- A locally charged chunk has the prescribed physical end exit exactly when it is greedy.
The residual path's first opcode is inspected with its full burst before any mutation. -/
theorem Chunk.close_iff_maximal {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es tail : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin)
    (valid : Local (P.fetch pub lib) z tail) (safe : c.Safe)
    (burst : ∀ e ∈ tail, e.action.extra ≤ fin.cap.val) :
    TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap =
      (chunkExit tail z, fin.bank pub z) ↔ Team.MaximalBlock (fun e => e.action.extra) c.block.val es tail := by
  obtain ⟨hb,_,_,hfin,_,_,_⟩ := run.clock safe
  cases tail with
  | nil =>
    change P.fetch pub lib z = .accept at valid
    have hk := (accept_iff P pub lib z).mp valid
    simp [TeamLocalClock.Loop.result, hk, chunkExit, Window.bank, Team.MaximalBlock, hb]
  | cons e xs =>
    have act := valid.1
    have eq := opcodeBurst_eq P pub lib z _ act
    have hr := result_action P pub lib z fin _ act (burst e (by simp))
    have max : Team.MaximalBlock (fun e : TeamRAM.Event w => e.action.extra) c.block.val es (e::xs) ↔
        fin.block.val < 1 + (opcodeBurst P z).val := by
      simp [Team.MaximalBlock, hb, eq]
      unfold TeamTapeHandoff.cost at hfin hb
      omega
    rw [hr, max, ← decision_handoff_iff fin.block.val fin.global.val (opcodeBurst P z).val]
    cases hd : decision fin.block.val fin.global.val (opcodeBurst P z).val <;>
      simp [TeamLocalClock.Loop.afterGuard, hd, chunkExit, Window.bank]

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteWork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP BurstRAM RAMTape TeamPrivateFragment
open RAMSerialization (WordRecord)

variable {w H p r k d a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}

/-- Additional workspace cleared when a new burst begins. -/
inductive Aux
  | reverse | marks | width | saved | high | guard (i : TeamBurstGuard.Port)

/-- Physical location of the guard, counter, and private-input assembly scratch. -/
def Aux.port : Aux → Port r k d
  | .reverse => .burst .privateReverse
  | .marks => .burst .marks
  | .width => .burst .width
  | .saved => .burst .saved
  | .high => .high
  | .guard i => .guard i

/-- A complete shared workspace at a callback boundary. The private input can be
occupied between a burst and the native routine to which it is passed. -/
structure Bank (hw : 2 ≤ w+1) (H : ℕ) (rs : List (WordRecord (w+1)))
    (input : List Bool) (s : Stacks (Port r k d)) : Prop where
  /-- The four old probe operands each fit one RAM word. -/
  short : ∀ i, (s (probe (.operand i))).length ≤ w
  /-- Shared widening and arithmetic scratch is available. -/
  scratch : s (probe .temp) = []
  /-- Four widened emitter words fit the sorting word width. -/
  lifted : ∀ i, (s (probe (.lifted i))).length ≤ w+1
  /-- Slots already serialized, with their exact order and remaining capacity. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ probe ∘ TeamProbeEmit.Port.buffer)
  /-- Reusable serializer fields fit one sorting word. -/
  fields : ∀ j, (s (probe (.buffer (.field j)))).length ≤ w+1
  /-- Remaining scratch discarded before a new burst takes at most a word per port. -/
  aux : ∀ i : Aux, (s i.port).length ≤ w
  /-- The real binary input supplied to the private call. -/
  raw : s (.burst .privateInput) = input
  /-- The private loader's other work stack is empty. -/
  temp : s .privateTemp = []
  /-- Native tapes start empty on every call. -/
  tracks : ∀ j, s (.track j) = []

/-- At an ordinary instruction boundary, the private input has also been cleared. -/
abbrev Ready (hw : 2 ≤ w+1) (H : ℕ) (rs : List (WordRecord (w+1))) (s : Stacks (Port r k d)) :=
  Bank hw H rs [] s

variable {rs : List (WordRecord (w+1))} {input : List Bool} {s : Stacks (Port r k d)}

/-- The physical view of an ordinary callback's returned local bank. -/
def withMemory (s : Stacks (Port r k d)) (b : Stacks (TeamMemoryCallback.Port r k)) : Stacks (Port r k d)
  | .clock (.isa j) => b (.inl j)
  | .clock .stamp => b (.inr (.inr false))
  | .clock .copyScratch => b (.inr (.inr true))
  | .burst (.probe j) => b (.inr (.inl j))
  | j => s j

/-- The dispatcher's exit corresponding to a fixed ordinary memory operation. -/
def memoryExit (pc : Fin p) : TeamMemoryCallback.Op r → TeamOpcode.Exit p r a
  | .load dst addr => .native (.read dst addr pc)
  | .store addr src => .native (.write addr src pc)

end TeamSite.Work

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteWorkBurst
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP BurstRAM RAMTape TeamPrivateFragment
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {r k w p a d m g H : ℕ} {hw : 2 ≤ w+1}
variable {rs : List (WordRecord (w+1))}

/-- Replace only the physical ports accessible to the burst submachine. -/
def withBurst (s : Stacks (Port r k d)) (u : Stacks (TeamBurstCallbackSetup.Port r)) : Stacks (Port r k d)
  | .clock (.isa (.reg i)) => u (.reg i)
  | .clock .stamp => u .stamp
  | .clock .maxBurst => u .maxBurst
  | .burst j => u (.step j)
  | .guard j => u (.guard j)
  | .high => u .high
  | j => s j

/-- Native return clears precisely the private stack ports. -/
def clearPrivate (s : Stacks (Port r k d)) : Stacks (Port r k d)
  | .burst .privateInput | .privateTemp | .track _ => []
  | j => s j

end TeamSite.Work

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteCallback
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP BurstRAM RAMTape TeamPrivateFragment
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)

variable {w H p r k a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}

@[simp] theorem signBit_sign (out : Option Bool) : signBit (TeamPrivateCall.sign out) = out := by
  rcases out with _ | (_ | _) <;> rfl

@[simp] theorem times_plus (sg : Option Bool) : Loop.times sg (signBit .plus) = sg := by
  rcases sg with _ | (_ | _) <;> rfl

/-- Uniform elementary instruction budget for a callback with a burst of length
`q` and private native clock `fuel`. -/
def eventBudget (w m g fuel q : ℕ) : ℕ :=
  1200*(q+1)*(w+1) + (fuel+1)*(3*(m*g)+2) + (2*g+4)*(q*w) + 2*(m*g)+20

end TeamSite.Work

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteSupplyGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices TeamTapeHandoff

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- Typed exit produced by the real processor's pre-instruction guard. -/
abbrev exit (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) :=
  (TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap).1

/-- Decode the event belonging to the prepared callback. -/
noncomputable def decode (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r)
    (c : Window w) (supply : Supply) :=
  let prep := TeamOpcode.prepare P pub s
  generate lib fuel c.cap.val prep.2 prep.1 supply

/-- Failure of a prepared callback before taking any physical choices. -/
inductive Invalid (bank : PrivateRAM.LogConfig w p r) : TeamOpcode.Exit p r a → Prop
  | nativeReject : Invalid bank (.native .reject)
  | nativeReturn (src : Fin r) : Invalid bank (.native (.returnState src))
  | badAddress (j : Fin a) (addr len : Fin r) (pc : Fin p)
      (overflow : 2^w < (bank.reg addr).val + (bank.reg len).val) :
      Invalid bank (.call j addr len pc)

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEndpoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM TeamLocalClock TeamPrivateFragment

variable {w p r k a d m g : ℕ} {Q Γ : Type}

/-- Shared physical stacks for a processor's incident frame and signed instruction loop. -/
inductive Port (r k d : ℕ) where
  | site (u : TeamSite.Port r k d)
  | incoming | outgoing | width | tag | pc | tmp | payload
  deriving DecidableEq, Fintype

/-- Startup consumes the incoming frame and fills the live loop's own registers. -/
def startup : Startup.Port r k → Port r k d
  | .clock u => .site (.clock u)
  | .wire => .incoming
  | .width => .width
  | .tmp => .tmp
  | .tag => .tag
  | .pc => .pc

/-- Finish reads the same physical register bank and consumes the candidate successor bits. -/
def finish : Finish.Port r k → Port r k d
  | .clock u => .site (.clock u)
  | .candidate => .outgoing
  | .tmp => .tmp
  | .payload => .payload

/-- Finite controller from public or predecessor startup to the signed block result. -/
inductive Label (P : TeamOpcode.Program p r k a) (Q : Type) (m g : ℕ) where
  | startup (last : Bool) (q : Startup.State p r)
  | loop (last : Bool) (q : TeamSite.Loop.Label P Q m g)
  | finish (sign : Option Bool) (q : Finish.Label p r k)
  | done (sign : Option Bool)
  | invalid

noncomputable instance (P : TeamOpcode.Program p r k a) [Fintype Q] : Fintype (Label P Q m g) :=
  derive_fintype% _

/-- Transition from a checked startup. Local signs begin positive at each processor. -/
def afterStartup {P : TeamOpcode.Program p r k a} (last : Bool) :
    TeamLocalClockPC.Outcome p → Label P Q m g
  | .live pc => .loop last (.clock (some false) (.enter pc))
  | .accepted => .finish (some false) (.enter .accepted last)
  | .reject => .invalid

/-- The program counter lives in finite control; halt serializes canonical zero instruction fields. -/
def closeMode : Option (Fin p) → Finish.Mode p
  | none => .accepted
  | some pc => .live pc

/-- A successful zero-weight private path has a verified frame and a distinct terminal
from a malformed incident frame. The enclosing processor sends every successful
path to its record-buffer and sorting checks. -/
def finishLabel {P : TeamOpcode.Program p r k a} (sign : Option Bool) (ok : Bool) :
    Label P Q m g := if ok then .done sign else .invalid

/-- The processor's finite signed stack machine. The controls before and after the
instruction loop never introduce path choices or multiply the path weight. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    StackCode (Port r k (m*g)) (Label P Q m g)
  | .startup last (.done out) => .goto (afterStartup last out)
  | .startup last q => (Startup.code p r k q).rename startup (.startup last)
  | .loop last (.close sg live) => .goto (.finish sg (.enter (closeMode live) last))
  | .loop _ .reject => .goto .invalid
  | .loop last q => (TeamSite.Loop.code P lib q).rename Port.site (.loop last)
  | .finish sg (.done ok) => .goto (finishLabel sg ok)
  | .finish sg q => (Finish.rows q).rename finish (.finish sg)
  | .done sg => .halt sg.isSome
  | .invalid => .halt false

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEndpointRuns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamLocalClock TeamPrivateFragment

variable {w p r k a m g d : ℕ} {Q Γ : Type}

/-- The Boolean condition tested by the endpoint's physical rows for the actual successor stream. -/
def valid (mode : Finish.Mode p) (last : Bool) (regs : Fin r → Word w) (elapsed : Word w)
    (candidate : List Bool) : Bool :=
  if last then mode.halted else decide ((Finish.frame mode regs elapsed).bits = candidate)

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSitePost
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMLayout RAMSort RAMBoundary Boundary

/-- Prepare and run the sorting stages, then check boundary records and all accumulated flags. -/
def complete : FiniteRoutine Port := prepareSort.followedBy terminal

/-- Step budget covering sorting initialization, all sorting stages, flag tests, and the final
boundary scan. -/
def budget (d e w nflags : ℕ) :=
  SortStartup.cost d (4*2^e) + SortStages.ticks (2+e) d w +
  (nflags + 2*2^(2+e)*(((2+e)+d+1).choose 2) + 4*d + 96*(2^(2+e)+1)*(w+1) + 7)

variable {d e w : ℕ}

end RAMTape.SitePost

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeSortingGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMBoundary SuccessorFields

/-- Physical named ports for the boundary guards and the sorting/terminal routine. -/
abbrev Port := Sorter.Port ⊕ SitePost.Port

/-- Decidable equality on the two sets of named ports. -/
@[implicit_reducible] def portDecidableEq : DecidableEq Port :=
  @instDecidableEqSum Sorter.Port SitePost.Port inferInstance inferInstance

attribute [local instance] portDecidableEq

def guardPort : Sorter.Port → Port
  | .valid => .inr SitePost.flagPort
  | k => .inl k

/-- Copy one five-word field to both operand stacks, then use the fixed raw equality verifier. -/
def checkBoundary (src : SitePost.Port) : FiniteRoutine Port :=
  (prependCopy (.inr src) (.inl .left) (.inl .tmp)).followedBy
    ((prependCopy (.inr src) (.inl .right) (.inl .tmp)).followedBy (Sorter.verify.onPorts guardPort))

/-- Stage the unary word width and check both physical boundary fields. -/
def guard : FiniteRoutine Port :=
  (prependCopy (.inr SitePost.widthPort) (.inl .width) (.inl .tmp)).followedBy
    ((checkBoundary SitePost.previousPort).followedBy (checkBoundary SitePost.sentPort))

/-- Complete named-stack checker. The post-pass consumes the canonicality flags. -/
def program : FiniteRoutine Port :=
  guard.followedBy (SitePost.complete.onPorts Sum.inr)

/-- At entry the original data occupies the post-pass ports and all auxiliary ports are empty. -/
def inputBank (p : Stacks SitePost.Port) : Stacks Port := Sum.elim (fun _ => []) p

def bank (p : Stacks SitePost.Port) (w : ℕ) (left right : List Bool) : Stacks Port
  | .inr k => p k
  | .inl .left => left
  | .inl .right => right
  | .inl .width => List.replicate w true
  | .inl _ => []

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeSorting
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMLayout RAMMemory RAMSerialization RAMSort RAMBoundary

attribute [local instance] portDecidableEq

variable {d e w : ℕ}

/-- Local block of canonical pairs after the emitter closes its buffer with empty slots. -/
def rawBlock (hw : 2 ≤ w) (e : ℕ) (v : Word d) (x : ℕ → Option (WordRecord w)) :
    Wires (2+e) (RawSlot w) :=
  fun i => (recordFormat hw).words (block (2+e) v.val x i)

/-- Initial physical bank for one virtual block. Each shared endpoint is supplied once. -/
def siteInput (hw : 2 ≤ w) (a : Fields d e w) (v : Word d) (x : ℕ → Option (WordRecord w)) :
    Stacks Port :=
  inputBank (SitePost.prestate v (incoming a v) (outgoing a v) (rawBlock hw e v x, [])
    ((List.ofFn (incidentBits (embedFields a) v)).drop (16*w)))

/-- Number of steps covering the boundary canonicality guard and the complete physical
memory post-pass with its two accumulated verdict bits. -/
def siteBudget (d e w : ℕ) := 205*w+46 + SitePost.budget d e w 2

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteCut
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape

/-- Input parser and initialized record buffer, public comparison-bit count, input-cutter
workspaces, and two post-pass banks for the virtual blocks of a single owner. -/
inductive Port where
  | entry (p : TeamTapeInput.Entry.Port)
  | suffixSize
  | work (p : InputPort)
  | post (lane : Bool) (p : SitePost.Port)
  deriving DecidableEq, Fintype

/-- The actual interior link stream retained by the input splitter. -/
abbrev source : Port := .entry (.inl (.cut .incident))

/-- The preserved padded address word also supplies the sorter-word width. -/
abbrev widthSource : Port := .entry (.inr .start)

abbrev count := Port.work .count
abbrev scratch := Port.work .tmp

/-- Three serialized fields of one virtual post-pass. -/
inductive Field where
  | previous | sent | comparisons
  deriving DecidableEq

/-- The exact post-pass destination used by the boundary and sorting checks. -/
def Field.sink : Field → SitePost.Port
  | .previous => SitePost.previousPort
  | .sent => SitePost.sentPort
  | .comparisons => SitePost.incidentPort

/-- Width source for a boundary field or comparison payload. -/
def template : Field → Port
  | .previous | .sent => widthSource
  | .comparisons => .suffixSize

/-- A boundary field has five words; a comparison payload uses one bit tally. -/
def copies : Field → ℕ
  | .previous | .sent => 5
  | .comparisons => 1

def marks_C144 (f : Field) : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => (WordCopy.mapWord scratch count (fun _ => true) (template f)).followedBy (marks_C144 f k)

def readerPorts (lane : Bool) (f : Field) : InputPort → Port
  | .input => source
  | .header => .post lane f.sink
  | p => .work p

/-- Extract one raw field in its original bit order; the sizes of endpoint records are five
times the physical word width. -/
def take (lane : Bool) (f : Field) : FiniteRoutine Port :=
  (marks_C144 f (copies f)).followedBy
    ((FiniteRoutine.ofRoutine (InputReader.readField .header)).onPorts (readerPorts lane f))

/-- Full poststate after one extraction. This specifies exactly which two stacks change. -/
def putField (s : Stacks Port) (lane : Bool) (f : Field) (data suffix : List Bool) : Stacks Port :=
  Function.update (Function.update s source suffix) (.post lane f.sink)
    (data ++ s (.post lane f.sink))

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeSortingLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMMemory RAMSerialization RAMSort

attribute [local instance] portDecidableEq

variable {w e d : ℕ}

/-- Pack all probes in one local row into their bounded physical read/write slots. -/
def packRow : (rs : List (TeamRecords.Record (Word w))) →
    (∀ r ∈ rs, ProbeFits r) → List (WordRecord w)
  | [], _ => []
  | r :: rs, hf => wordPair r (hf r (by simp)) ++ packRow rs (fun z hz => hf z (List.mem_cons_of_mem _ hz))

/-- Widening the serialized slots gives the exact chronology-preserving expansion. -/
theorem packRow_decode (rs : List (TeamRecords.Record (Word w))) (hf) :
    (packRow rs hf).map WordRecord.record = rs.flatMap TeamRecords.pair := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [packRow, wordPair_decode, ih]

/-- Row-major packed record array. Missing positions within a block, and addresses past
the last virtual block, have the unique empty slot. -/
def rowInput (e : ℕ) (rows : Word d → List (WordRecord w)) (i : ℕ) : Option (WordRecord w) :=
  if hv : i / 2^(2+e) < 2^d then (rows ⟨i / 2^(2+e), hv⟩)[i % 2^(2+e)]? else none

theorem rowInput_at (rows : Word d → List (WordRecord w)) (v : Word d)
    (i : Word (2+e)) : block (2+e) v.val (rowInput e rows) i = (rows v)[i.val]? := by
  simp [block, rowInput, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt i.isLt,
    Nat.mul_comm v.val, Nat.mod_eq_of_lt i.isLt, v.isLt]

theorem row_occupied (rows : Word d → List (WordRecord w)) (v : Word d)
    (hfit : (rows v).length ≤ 4*2^e) :
    (List.ofFn (block (2+e) v.val (wire (rowInput e rows)))).filterMap OrderedSlot.record =
      (rows v).map WordRecord.record := by
  have eq : block (2+e) v.val (wire (rowInput e rows)) = fun i =>
      OrderedSlot.mk (((RecordBuffer.slots (2^e) (rows v)) (recordPosition e i)).map WordRecord.record) := by
    funext i
    apply congrArg OrderedSlot.mk
    apply congrArg (Option.map WordRecord.record)
    exact rowInput_at rows v i
  rw [eq, List.ofFn_congr (record_width e)]
  have hl : (List.ofFn fun i : Fin (4*2^e) =>
      OrderedSlot.mk (((RecordBuffer.slots (2^e) (rows v)) i).map WordRecord.record)) =
      (List.ofFn (RecordBuffer.slots (2^e) (rows v))).map
        (fun r => OrderedSlot.mk (r.map WordRecord.record)) := by rw [List.map_ofFn]; rfl
  change (List.ofFn fun i : Fin (4*2^e) =>
    OrderedSlot.mk (((RecordBuffer.slots (2^e) (rows v)) i).map WordRecord.record)).filterMap _ = _
  rw [hl, RecordBuffer.slots_list _ _ hfit, List.filterMap_map]
  simp [List.filterMap_append, List.filterMap_map]

/-- Recover every active slot exactly once and erase all padding in the global input. -/
theorem occupied_rowInput (rows : Word d → List (WordRecord w)) (hfit : ∀ v, (rows v).length ≤ 4*2^e) :
    occupied ((2+e)+d) (rowInput e rows) = (List.ofFn rows).flatten.map WordRecord.record := by
  rw [occupied, ← flatten_ofFn_blocks, List.filterMap_flatten, List.map_flatten]
  simp only [List.map_ofFn, Function.comp_def, row_occupied rows _ (hfit _)]

/-- The layout assigns each real processor its own original row and every virtual padding
processor an empty row. -/
def padRows {r : ℕ} {α : Type*} (rows : Fin r → List α) (v : Word (Nat.clog 2 r)) : List α :=
  if hv : v.val < r then rows ⟨v.val, hv⟩ else []

/-- Power-of-two padding adds no occupied records to the chronological concatenation. -/
theorem flatten_padRows {r : ℕ} {α : Type*} (rows : Fin r → List α) :
    (List.ofFn (padRows rows)).flatten = (List.ofFn rows).flatten := by
  let extra := 2 ^ Nat.clog 2 r - r
  have heq : 2 ^ Nat.clog 2 r = r+extra := by have := Nat.le_pow_clog (b := 2) (by decide) r; dsimp [extra]; omega
  rw [List.ofFn_congr heq, List.ofFn_add, List.flatten_append]
  have lhs : (fun i : Fin r => padRows rows (Fin.cast heq.symm (Fin.castAdd extra i))) = rows := by
    funext i; simp [padRows, i.isLt]
  have rhs : (fun i : Fin extra => padRows rows (Fin.cast heq.symm (Fin.natAdd r i))) =
      fun _ => [] := by funext i; simp [padRows]
  have he : ∀ k : ℕ, (List.replicate k ([] : List α)).flatten = [] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  simp only [rhs, List.ofFn_const, he, List.append_nil]
  exact congrArg (fun f : Fin r → List α => (List.ofFn f).flatten) lhs

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeSortingLanes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting.Lanes

open VPVNP RAMTape

def onAccept {K Q : Type} (r : Routine K Q) : Routine K Q where
  entry := r.entry
  code q := match r.code q with
    | .halt true => .goto none
    | op => op

variable {K : Type} [DecidableEq K]

/-- Sequential conjunction of two closed finite checkers on distinct banks, with the
accepting first checker handing off normally to the second. -/
def both (r : FiniteRoutine K) : FiniteRoutine (Bool × K) :=
  ((FiniteRoutine.ofRoutine (onAccept r.body)).onPorts (Prod.mk false)).followedBy
    (r.onPorts (Prod.mk true))

attribute [local instance] TeamTapeSorting.portDecidableEq

end TeamTapeSorting.Lanes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteChunkSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock

variable {w p r k a : ℕ}

/-- Initial local and global countdowns installed from a decoded elapsed timestamp. -/
def blockWindow (H limit elapsed cap : Word w) : Window w :=
  ⟨H, packed w (limit.val - elapsed.val), elapsed, cap⟩

theorem blockWindow_total (H limit elapsed cap : Word w) (ht : elapsed ≤ limit) :
    limit.val = (blockWindow H limit elapsed cap).elapsed.val + (blockWindow H limit elapsed cap).global.val := by
  change limit.val = elapsed.val + (packed w (limit.val - elapsed.val)).val
  have h : elapsed.val ≤ limit.val := ht
  rw [packed_val (lt_of_le_of_lt (Nat.sub_le _ _) limit.isLt)]; omega

theorem blockWindow_safe (H limit elapsed cap : Word w) (ht : elapsed ≤ limit) :
    (blockWindow H limit elapsed cap).Safe := by
  unfold Window.Safe
  rw [← blockWindow_total H limit elapsed cap ht]
  exact limit.isLt

/-- A local row with its actual finite-PC run and observed end exit. The tail determines
which next opcode the greedy test must inspect. -/
def ChargedRow (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) (input : Frame w r) (es tail : List (TeamRAM.Event w)) (output : Frame w r) : Prop :=
  match input with
  | .accepted elapsed => es = [] ∧ elapsed ≤ limit ∧ output = .accepted elapsed
  | .live word regs elapsed =>
    elapsed ≤ limit ∧ ∃ (pc : Fin p) (z : TeamOpcode.State w p r) (fin : Window w),
      word = packed w pc.val ∧
      Chunk (P.fetch pub lib) ⟨pc,regs⟩ (blockWindow H limit elapsed cap) es z fin ∧
      TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap = (chunkExit tail z, fin.bank pub z) ∧
      output = Finish.frame (chunkMode tail z) z.reg fin.elapsed

/-- All rows of the actual native finite-PC schedule with one transmitted frame at each end. -/
def ChargedRows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) : Frame w r → List (List (TeamRAM.Event w)) → List (Frame w r) → Prop
  | _, [], fs => fs = []
  | _, _ :: _, [] => False
  | f, es::rows, next::fs => ChargedRow P pub lib H limit cap f es rows.flatten next ∧
    ChargedRows P pub lib H limit cap next rows fs

theorem accept_of_exit (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (z : TeamOpcode.State w p r) (fin : Window w)
    (accept : (TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap).1 = .accepted) :
    P.fetch pub lib z = .accept := by
  apply (accept_iff P pub lib z).mpr
  cases h : TeamLocalClock.Loop.kind P z.pc with
  | accept => rfl
  | reject => simp [TeamLocalClock.Loop.result, h] at accept
  | ordinary =>
    cases hd : decision fin.block.val fin.global.val 0 <;>
      simp [TeamLocalClock.Loop.result, h, TeamLocalClock.Loop.afterGuard, hd] at accept
  | burst j =>
    by_cases size : z.reg j ≤ fin.cap
    · cases hd : decision fin.block.val fin.global.val (z.reg j).val <;>
        simp [TeamLocalClock.Loop.result, h, size, TeamLocalClock.Loop.afterGuard, hd] at accept
    · simp [TeamLocalClock.Loop.result, h, size] at accept

/-- Propagating an accepted status forces every subsequent block to be empty. -/
theorem ChargedRows.empty_halted {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap elapsed : Word w}
    {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (hs : ChargedRows P pub lib H limit cap (.accepted elapsed) rows frames) : rows.flatten = [] := by
  induction rows generalizing frames with
  | nil => rfl
  | cons es rest ih =>
    cases frames with
    | nil => exact False.elim hs
    | cons f fs =>
      obtain ⟨rfl,_,rfl⟩ := hs.1
      simpa only [List.flatten_cons, List.nil_append] using ih hs.2

/-- Physical rows recover the whole finite-PC local path by concatenating the actual
charged chunks across the shared PC/register frames. No row is given the validity
of a future native path. -/
theorem ChargedRows.local_live {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap elapsed : Word w} {s : TeamOpcode.State w p r}
    {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (hs : ChargedRows P pub lib H limit cap (.live (packed w s.pc.val) s.reg elapsed) rows frames)
    (fits : p ≤ 2^w) (ne : rows ≠ []) : TeamRAM.Local (P.fetch pub lib) s rows.flatten := by
  induction rows generalizing s elapsed frames with
  | nil => contradiction
  | cons es rest ih =>
    cases frames with
    | nil => exact False.elim hs
    | cons next fs =>
      obtain ⟨entry,regs⟩ := s
      obtain ⟨_,pc,z,fin,hw,run,close,rfl⟩ := hs.1
      have eq : entry = pc := by
        apply Fin.ext
        simpa only [packed_val (entry.isLt.trans_le fits), packed_val (pc.isLt.trans_le fits)] using congrArg Fin.val hw
      subst pc
      apply run.append_local
      cases hh : rest.flatten with
      | nil =>
        have hc := congrArg Prod.fst close
        simp only [chunkExit, hh, List.isEmpty_nil, ite_true] at hc
        exact accept_of_exit P pub lib z fin hc
      | cons e xs =>
        have tail := hs.2
        simp only [chunkMode, hh, List.isEmpty_cons, Bool.false_eq_true, ite_false, Finish.frame] at tail
        have nrest : rest ≠ [] := by rintro rfl; simp at hh
        rw [← hh]
        exact ih tail nrest

/-- A checked row followed by the checked remainder is greedy and its actual serialized
result equals the word-PC successor. The lookahead comes from that shared successor's
physical rows, or from the current physical accept instruction at the end. -/
theorem ChargedRow.spec {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f next : Frame w r} {es : List (TeamRAM.Event w)}
    {rest : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (h : ChargedRow P pub lib H limit cap f es rest.flatten next)
    (tail : ChargedRows P pub lib H limit cap next rest frames) (fit : p ≤ 2^w)
    (bound : ∀ e ∈ rest.flatten, e.action.extra ≤ cap.val) :
    Team.MaximalBlock (fun e => e.action.extra) H.val es rest.flatten ∧
      nextFrame (Model.wordFetch P pub lib) limit f es = some next := by
  cases f with
  | accepted t =>
    obtain ⟨rfl,ht,rfl⟩ := h
    simp [tail.empty_halted, Team.MaximalBlock, RAMBuckets.cost, nextFrame, ht]
  | live word regs elapsed =>
    obtain ⟨ht,pc,z,fin,rfl,run,hclose,rfl⟩ := h
    have safe := blockWindow_safe H limit elapsed cap ht
    have same := (run.clock safe).2.2.2.2.2.2
    have localPath : TeamRAM.Local (P.fetch pub lib) z rest.flatten := by
      cases hh : rest.flatten with
      | nil =>
        have hc := congrArg Prod.fst hclose
        simp only [chunkExit, hh, List.isEmpty_nil, ite_true] at hc
        exact accept_of_exit P pub lib z fin hc
      | cons e xs =>
        simp only [chunkMode, hh, List.isEmpty_cons, Bool.false_eq_true, ite_false, Finish.frame] at tail
        rw [← hh]
        exact tail.local_live fit (by rintro rfl; simp at hh)
    exact ⟨(run.close_iff_maximal localPath safe (fun e he => same ▸ bound e he)).mp hclose,
      run.nextFrame localPath fit limit (blockWindow_total H limit elapsed cap ht)⟩

/-- A checked schedule induces the greedy partition and the canonical shared frame chain. -/
theorem ChargedRows.spec {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f : Frame w r} {rows : List (List (TeamRAM.Event w))}
    {fs : List (Frame w r)} (hs : ChargedRows P pub lib H limit cap f rows fs) (fit : p ≤ 2^w)
    (bound : ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val) :
    Team.ValidBlocks (fun e => e.action.extra) H.val rows ∧ Chain (Model.wordFetch P pub lib) limit f rows fs := by
  induction rows generalizing f fs with
  | nil => exact ⟨trivial, hs⟩
  | cons es rest ih =>
    cases fs with
    | nil => exact False.elim hs
    | cons next tail =>
      have bb (e) (he : e ∈ rest.flatten) := bound e (List.mem_append_right es he)
      obtain ⟨hmax,hnext⟩ := hs.1.spec hs.2 fit bb
      obtain ⟨hblocks,hchain⟩ := ih hs.2 bb
      exact ⟨⟨hmax,hblocks⟩,hnext,hchain⟩

theorem exists_rows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w)
    (s : TeamOpcode.State w p r) (elapsed : Word w) (input : Frame w r)
    (hin : input = .live (packed w s.pc.val) s.reg elapsed ∨ (P.fetch pub lib s = .accept ∧ input = .accepted elapsed))
    (rows : List (List (TeamRAM.Event w))) (path : TeamRAM.Local (P.fetch pub lib) s rows.flatten)
    (bounds : ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val) (time : elapsed.val + cost rows.flatten ≤ limit.val)
    (greedy : Team.ValidBlocks (fun e => e.action.extra) H.val rows) :
    ∃ fs, ChargedRows P pub lib H limit cap input rows fs := by
  induction rows generalizing s elapsed input with
  | nil => exact ⟨[],rfl⟩
  | cons es rest ih =>
    change elapsed.val + cost (es ++ rest.flatten) ≤ limit.val at time
    rw [show cost (es ++ rest.flatten) = cost es + cost rest.flatten from RAMBuckets.cost_append ..] at time
    have ht : elapsed ≤ limit := show elapsed.val ≤ limit.val by omega
    have bb (e) (he : e ∈ rest.flatten) := bounds e (List.mem_append_right es he)
    rcases hin with rfl | ⟨ha,rfl⟩
    · let c := blockWindow H limit elapsed cap
      have hc := blockWindow_total H limit elapsed cap ht
      have safe := blockWindow_safe H limit elapsed cap ht
      obtain ⟨z,fin,run,valid⟩ := chunk_of_prefix (c := c) path
        (fun e he => bounds e (List.mem_append_left _ he)) greedy.1.1
        (by change cost es ≤ (packed w (limit.val-elapsed.val)).val; rw [packed_val (lt_of_le_of_lt (Nat.sub_le _ _) limit.isLt)]; omega) safe
      obtain ⟨_,_,_,_,_,clock,capEq⟩ := run.clock safe
      have localBurst (e) (he : e ∈ rest.flatten) : e.action.extra ≤ fin.cap.val := capEq ▸ bb e he
      have finish := (run.close_iff_maximal valid safe localBurst).mpr greedy.1
      let next := Finish.frame (chunkMode rest.flatten z) z.reg fin.elapsed
      have hrow : ChargedRow P pub lib H limit cap (.live (packed w s.pc.val) s.reg elapsed) es rest.flatten next :=
        ⟨ht,s.pc,z,fin,rfl,run,finish,rfl⟩
      have cont : next = .live (packed w z.pc.val) z.reg fin.elapsed ∨
          (P.fetch pub lib z = .accept ∧ next = .accepted fin.elapsed) := by
        cases hh : rest.flatten with
        | nil => exact Or.inr ⟨by rw [hh] at valid; exact valid, by simp [next, chunkMode, hh, Finish.frame]⟩
        | cons => exact Or.inl (by simp [next, chunkMode, hh, Finish.frame])
      obtain ⟨fs,hfs⟩ := ih z fin.elapsed next cont valid bb
        (by rw [clock]; change elapsed.val + cost es + cost rest.flatten ≤ limit.val; omega) greedy.2
      exact ⟨next::fs,hrow,hfs⟩
    · have empty : es ++ rest.flatten = [] := by
        cases he : es ++ rest.flatten with
        | nil => rfl
        | cons e xs =>
          change TeamRAM.Local (P.fetch pub lib) s (es ++ rest.flatten) at path
          rw [he] at path
          have h := path.1
          simp [ha, TeamRAM.Instr.action] at h
      obtain ⟨rfl,htail⟩ := List.append_eq_nil_iff.mp empty
      have cont : TeamRAM.Local (P.fetch pub lib) s rest.flatten := by rw [htail]; exact ha
      obtain ⟨fs,hfs⟩ := ih s elapsed (.accepted elapsed) (Or.inr ⟨ha,rfl⟩) cont bb
        (by simpa only [htail, cost, RAMBuckets.cost, Nat.add_zero] using (show elapsed.val ≤ limit.val from ht)) greedy.2
      exact ⟨.accepted elapsed::fs,⟨rfl,ht,rfl⟩,hfs⟩

/-- For any locally accepting, burst- and time-bounded complete path, every proposed
partition and proposed list of frames are accepted by the finite-PC charged rows exactly
when the partition is greedy and the full-word chain accepts those same frames. -/
theorem chargedRows_iff (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (fit : p ≤ 2^w)
    (s : TeamOpcode.State w p r) (rows : List (List (TeamRAM.Event w))) (fs : List (Frame w r))
    (path : TeamRAM.Local (P.fetch pub lib) s rows.flatten) (bounds : ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val)
    (time : cost rows.flatten ≤ limit.val) :
    ChargedRows P pub lib H limit cap (initial (packed w s.pc.val) s.reg) rows fs ↔
      Team.ValidBlocks (fun e => e.action.extra) H.val rows ∧
      Chain (Model.wordFetch P pub lib) limit (initial (packed w s.pc.val) s.reg) rows fs := by
  refine ⟨fun h => h.spec fit bounds, ?_⟩
  rintro ⟨hg,hc⟩
  obtain ⟨fs',hs⟩ := exists_rows P pub lib H limit cap s 0 _ (Or.inl rfl) rows path bounds (by simpa using time) hg
  obtain rfl := chain_unique _ _ (hs.spec fit bounds).2 hc
  exact hs

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteChunkJoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock Filter

variable {w p r k a teams h : ℕ}

/-- Local accepting path replay is invariant under finite-PC encoding, including the
precise sign and old-word data required at each continuation. -/
theorem local_encode (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (fits : p ≤ 2^w) (s : TeamOpcode.State w p r) (es : List (TeamRAM.Event w)) :
    TeamRAM.Local (Model.wordFetch P pub lib) (Model.encode s) es ↔ TeamRAM.Local (P.fetch pub lib) s es := by
  induction es generalizing s with
  | nil =>
    change Model.wordFetch P pub lib (Model.encode s) = .accept ↔ P.fetch pub lib s = .accept
    rw [Model.fetch_encode P pub lib fits]
    cases P.fetch pub lib s <;> simp [Model.mapControl]
  | cons e xs ih =>
    simp only [TeamRAM.Local, Model.fetch_encode P pub lib fits, Model.action_mapControl, Model.advance_mapControl]
    apply and_congr_right
    intro _
    cases ha : (P.fetch pub lib s).advance e.choices e.old with
    | none => simp
    | some z =>
      obtain ⟨next,sg⟩ := z
      simp [ih]

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencySchedules
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock

variable {w p r k a teams : ℕ}

/-- A complete finite-PC checked schedule from the public live state recovers its
native local accepting path, by concatenating checked rows across their shared
register frames. At least one row is required. -/
theorem ChargedRows.local_initial {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {start : TeamOpcode.State w p r}
    {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (hs : ChargedRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg) rows frames)
    (fits : p ≤ 2^w) (ne : rows ≠ []) :
    TeamRAM.Local (P.fetch pub lib) start rows.flatten :=
  hs.local_live fits ne

def array {α : Type*} (xs : List α) (size : xs.length = teams) (i : Fin teams) : α :=
  xs[i.val]'(size.symm ▸ i.isLt)

theorem ofFn_array {α : Type*} (xs : List α) (size : xs.length = teams) :
    List.ofFn (array xs size) = xs := by
  apply List.ext_getElem (by simp [size])
  intro i h₁ h₂; simp [array]

/-- The exact finite hypotheses of the greedy decomposition suffice for one and only
one array of actual charged rows and outgoing frames. The final processor has the
canonical accepted status at the exact total tick count. -/
theorem existsUnique_schedule (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (fits : p ≤ 2^w) (hr : 0 < teams)
    (start : TeamOpcode.State w p r) (es : List (TeamRAM.Event w))
    (path : TeamRAM.Local (P.fetch pub lib) start es) (bound : ∀ e ∈ es, e.action.extra ≤ cap.val)
    (time : cost es ≤ limit.val) (capacity : cost es ≤ teams*(H.val-cap.val)) :
    ∃! rows : (Fin teams → List (TeamRAM.Event w)) × (Fin teams → Frame w r),
      (List.ofFn rows.1).flatten = es ∧
      ChargedRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg) (List.ofFn rows.1) (List.ofFn rows.2) ∧
      (List.ofFn rows.2).getLast? = some (.accepted (packed w (cost es))) := by
  obtain ⟨bs,⟨hb,hf,hg⟩,hu⟩ := Team.existsUnique_teamBlocks (fun e : TeamRAM.Event w => e.action.extra)
    H.val cap.val teams es bound capacity
  let input := initial (packed w start.pc.val) start.reg
  let src := Model.wordFetch P pub lib
  have wordPath := (local_encode P pub lib fits start es).mpr path
  obtain ⟨fs,hc,hlen,hend⟩ := exists_chain src (Model.encode start) 0 limit input (Or.inl rfl)
    bs (hf ▸ wordPath) (by simpa only [hf, Fin.val_zero, Nat.zero_add] using time)
  have nonempty : bs ≠ [] := by rintro rfl; simp at hb; omega
  have hrow := (chargedRows_iff P pub lib H limit cap fits start bs fs (hf ▸ path)
    (fun e he => bound e (hf ▸ he)) (hf ▸ time)).mpr ⟨hg,hc⟩
  have hlast : fs.getLast? = some (.accepted (packed w (cost es))) := by simpa only [hf, Fin.val_zero, Nat.zero_add] using hend nonempty
  let rb := array bs hb
  let rf := array fs (hlen.trans hb)
  have eb : List.ofFn rb = bs := ofFn_array bs hb
  have ef : List.ofFn rf = fs := ofFn_array fs (hlen.trans hb)
  refine ⟨(rb,rf),?_,?_⟩
  · simpa only [eb,ef] using And.intro hf (And.intro hrow hlast)
  · rintro ⟨blocks,out⟩ ⟨flat,checked,_⟩
    obtain ⟨maximal, chain⟩ := checked.spec fits (fun e he => bound e (flat ▸ he))
    have eql := hu (List.ofFn blocks) ⟨List.length_ofFn,flat,maximal⟩
    rw [eql] at chain
    have eqf := chain_unique src limit chain hc
    exact Prod.ext (List.ofFn_injective (eql.trans eb.symm)) (List.ofFn_injective (eqf.trans ef.symm))

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteSupply
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- End of a processor's local execution. A handoff retains the final state's PC. -/
inductive Verdict where
  | accepted | handoff | reject
  deriving DecidableEq

/-- Exact guarded instruction history for a single processor on one branch supply.
The final state/window are the ones reached after the listed successful events. -/
inductive Run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) :
    TeamOpcode.State w p r → Window w → Supply → List (TeamRAM.Event w) →
    TeamOpcode.State w p r → Window w → Verdict → Prop
  | accept {s c supply} (terminal : exit P pub s c = .accepted) :
      Run P pub lib fuel s c supply [] s c .accepted
  | handoff {s c supply} (refused : exit P pub s c = .handoff s.pc) :
      Run P pub lib fuel s c supply [] s c .handoff
  | rejectGuard {s c supply} (refused : exit P pub s c = .reject) :
      Run P pub lib fuel s c supply [] s c .reject
  | rejectCallback {s c supply} (admitted : exit P pub s c = .callback (TeamOpcode.prepare P pub s).1)
      (failed : decode P pub lib fuel s c supply = none)
      (reason : Invalid (TeamOpcode.prepare P pub s).2 (TeamOpcode.prepare P pub s).1) :
      Run P pub lib fuel s c supply [] s c .reject
  | cons {s c supply z es last fin verdict}
      (admitted : exit P pub s c = .callback (TeamOpcode.prepare P pub s).1)
      (decoded : decode P pub lib fuel s c supply = some z)
      (fits : c.Fits z.event.action.extra)
      (tail : Run P pub lib fuel z.state (c.charge z.event.action.extra) (drop supply z.bits.length) es last fin verdict) :
      Run P pub lib fuel s c supply (z.event::es) last fin verdict

variable {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : Fin a → Macro Q Γ m g}
  {fuel : ℕ} {s last : TeamOpcode.State w p r} {c fin : Window w} {supply : Supply}
  {es : List (TeamRAM.Event w)} {verdict : Verdict}

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteSupplyBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP BurstRAM RAMTape TeamTapeHandoff

variable {w p r k a : ℕ}

/-- Physical register bank returned by the guarded fetch. -/
abbrev outputBank (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) :=
  (TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap).2

def expected (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) : TeamLocalClock.Loop.Exit p r a → Stacks (TeamLocalClock.Port r k)
  | .callback _ => (c.charge (opcodeBurst P s).val).callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first
  | _ => c.bank pub s

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamPrivateFragment TeamTapeHandoff
open BurstRAM (Word wordBits)
open RAMSerialization (WordRecord)
open TeamRAM (Event)
open TeamEventRecords (physicalSlots)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- Uniform cost of fetching, charging, executing and clearing one callback. -/
def instructionBudget (w m g fuel q : ℕ) : ℕ :=
  1050*(w+1)^2 + Work.eventBudget w m g fuel q + (w+1)

/-- Complete sequence of physically stored slots from a chronological list of events. -/
abbrev chunkSlots (t : ℕ) (es : List (Event w)) := TeamEventRecords.historySlots t es

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP Filter

/-- Total physical stack-instruction bound for a given block of local events. -/
def chunkBudget (w m g fuel : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  (es.map fun e => instructionBudget w m g fuel e.action.extra).sum

@[simp] theorem chunkBudget_nil (w m g fuel : ℕ) :
    chunkBudget w m g fuel ([] : List (TeamRAM.Event w)) = 0 := rfl

@[simp] theorem chunkBudget_cons (w m g fuel : ℕ) (e : TeamRAM.Event w) (es : List (TeamRAM.Event w)) :
    chunkBudget w m g fuel (e::es) = instructionBudget w m g fuel e.action.extra + chunkBudget w m g fuel es := rfl

/-- Per logical tick, bound the instruction's overhead, native clock and data movement. -/
def tickBudget (w m g fuel : ℕ) : ℕ :=
  instructionBudget w m g fuel 0 + (2*g+4)*w

/-- The terminal fetch and possible deterministic range rejection. -/
def closeBudget (w : ℕ) : ℕ :=
  1050*(w+1)^2 + 1 + TeamBurstCallback.rejectCost w

/-- Fixed coefficient for the per-tick estimate of this machine, independent of
word width, processor index, register values and the choices made on the path. -/
def coefficient (m g : ℕ) := 7000 + 2*g + 12*(m*g)

end TeamSite.Work

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyExits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock

variable {w p r k a teams : ℕ}

/-- The semantic certificate of one actual physical endpoint, reading only the incident
input/output state and its own charged signed events. -/
def EndpointRow (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) (input : Frame w r) (es : List (TeamRAM.Event w)) (output : Frame w r) : Prop :=
  match input with
  | .accepted elapsed => es = [] ∧ elapsed ≤ limit ∧ output = .accepted elapsed
  | .live word regs elapsed =>
    elapsed ≤ limit ∧ ∃ (pc : Fin p) (z : TeamOpcode.State w p r) (fin : Window w),
      word = packed w pc.val ∧ Chunk (P.fetch pub lib) ⟨pc,regs⟩ (blockWindow H limit elapsed cap) es z fin ∧
      ((TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap =
          (.accepted,fin.bank pub z) ∧ output = .accepted fin.elapsed) ∨
        (TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap =
          (.handoff z.pc,fin.bank pub z) ∧ output = .live (packed w z.pc.val) z.reg fin.elapsed))

/-- Consecutive physical rows identify only their adjacent frames. -/
def EndpointRows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) : Frame w r → List (List (TeamRAM.Event w)) → List (Frame w r) → Prop
  | _, [], fs => fs = []
  | _, _ :: _, [] => False
  | f, es::rows, next::fs => EndpointRow P pub lib H limit cap f es next ∧ EndpointRows P pub lib H limit cap next rows fs

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamEventRecords
open BurstRAM (Word Memory)
open TeamProbeEmit (widen widenRecord)
variable {w r : ℕ}

/-- Charged time offset of a real site's first instruction, before adding the initial tick. -/
def blockOffset (blocks : Fin r → List (Event w)) (j : Fin r) : ℕ :=
  RAMBuckets.cost (fun e => e.action.extra) ((List.ofFn blocks).take j.val).flatten

/-- Typed slots appended by the real instruction interpreter. -/
abbrev historySlots {w : ℕ} := @TeamEventRecords.historySlots w

/-- Local chronological four-word fields in the real buffer's interleaved order. -/
def rowFields (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) (j : Fin r) :
    List (TeamRecords.Record (Word (w+1))) :=
  TeamTapeInputEmit.probes (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    (historyFields (1+blockOffset blocks j) (blocks j)).map widenRecord

/-- Typed slots entering the real processor's final memory pass. -/
def realRows (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) (j : Fin r) :
    List (WordRecord (w+1)) :=
  TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    historySlots (1+blockOffset blocks j) (blocks j)

/-- Logical chronology, with all initializations preceding the whole block trace. -/
def chronology (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    List (TeamRecords.Record (Word (w+1))) :=
  TeamTapeInputEmit.probes (w+1) 0 (List.ofFn input).flatten ++
    (historyFields 1 (List.ofFn blocks).flatten).map widenRecord

theorem probes_append (k a : ℕ) (xs ys : List Bool) :
    TeamTapeInputEmit.probes k a (xs++ys) = TeamTapeInputEmit.probes k a xs ++
      TeamTapeInputEmit.probes k (a+xs.length) ys := by
  induction xs generalizing a with
  | nil => simp [TeamTapeInputEmit.probes]
  | cons x xs ih =>
    simp only [List.cons_append,TeamTapeInputEmit.probes,ih,List.length_cons]
    rw [show a+1+xs.length = a+(xs.length+1) by omega]

theorem flatten_input (k a : ℕ) (input : Fin r → List Bool) :
    (List.ofFn fun j => TeamTapeInputEmit.probes k (a+TeamTapeInputEmit.rowStart input j) (input j)).flatten =
      TeamTapeInputEmit.probes k a (List.ofFn input).flatten := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons, probes_append]
    simp only [TeamTapeInputEmit.rowStart, Fin.val_zero, List.take_zero, List.flatten_nil, List.length_nil, Nat.add_zero]
    congr 1
    rw [← ih (a+(input 0).length) (fun i => input i.succ)]
    simp [TeamTapeInputEmit.rowStart,List.ofFn_succ,Nat.add_assoc]

theorem flatten_blocks (t : ℕ) (blocks : Fin r → List (Event w)) :
    (List.ofFn fun j => historyFields (t+blockOffset blocks j) (blocks j)).flatten =
      historyFields t (List.ofFn blocks).flatten := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons, history_append]
    simp only [blockOffset,Fin.val_zero,List.take_zero,List.flatten_nil,RAMBuckets.cost,Nat.add_zero]
    congr 1
    rw [← ih (t+RAMBuckets.cost (fun e => e.action.extra) (blocks 0)) (fun i => blocks i.succ)]
    simp [blockOffset,List.ofFn_succ,Nat.add_assoc]

theorem interleave {α : Type*} (xs ys : Fin r → List α) :
    ((List.ofFn xs).flatten++(List.ofFn ys).flatten).Perm
      (List.ofFn fun j => xs j++ys j).flatten := by
  have h := List.flatMap_append_perm (List.ofFn (id : Fin r → Fin r)) xs ys
  simpa only [List.flatMap_def,List.map_ofFn,Function.comp_id,Function.comp_def,id_eq] using h

/-- Reading all real rows changes only the placement of the time-zero records. -/
theorem chronology_perm (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    (chronology input blocks).Perm (List.ofFn (rowFields input blocks)).flatten := by
  have init := flatten_input (w+1) 0 input
  simp only [Nat.zero_add] at init
  have events := congrArg (List.map (TeamProbeEmit.widenRecord (w := w))) (flatten_blocks 1 blocks)
  simp only [List.map_flatten,List.map_ofFn,Function.comp_def] at events
  unfold chronology
  rw [← init,←events]
  exact interleave _ _

theorem physicalSlots_decode (t : ℕ) (e : Event w)
    (hf : ∀ z ∈ (eventFields t e).map widenRecord, TeamTapeSorting.ProbeFits z) :
    (physicalSlots t e).map WordRecord.record = physicalFields t e := by
  have he := TeamTapeSorting.packRow_decode ((eventFields t e).map widenRecord) hf
  rw [physicalSlots_of_decode t e _ he]
  exact he

/-- The actual bit-level block emission decodes to all and only its widened logical fields. -/
theorem historySlots_decode (t : ℕ) (es : List (Event w))
    (hf : ∀ z ∈ (historyFields t es).map widenRecord, TeamTapeSorting.ProbeFits z) :
    (historySlots t es).map WordRecord.record =
      ((historyFields t es).map widenRecord).flatMap TeamRecords.pair := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historySlots,TeamEventRecords.historySlots,historyFields,List.map_append,List.flatMap_append]
    have hs := physicalSlots_decode t e (fun z hz => hf z (by simpa [historyFields] using Or.inl hz))
    have ht := ih (t+(1+e.action.extra)) (fun z hz => hf z (by simpa [historyFields] using Or.inr hz))
    rw [hs,ht,physicalFields]

/-- Under the word bounds each real processor's typed buffer is exactly the canonical
pair encoding of its interleaved row. -/
theorem realRows_eq_packRow (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (size : 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1))
    (hf : ∀ z ∈ rowFields input blocks j, TeamTapeSorting.ProbeFits z) :
    realRows input blocks j = TeamTapeSorting.packRow (rowFields input blocks j) hf := by
  apply (List.map_injective_iff.mpr WordRecord.record_injective)
  rw [TeamTapeSorting.packRow_decode,realRows,List.map_append,TeamTapeInputEmit.records_decode _ size,
    historySlots_decode _ _ (fun z hz => hf z (List.mem_append_right _ hz))]
  simp only [rowFields,List.flatMap_append]

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamRAM TeamEventRecords
open BurstRAM (Word)
variable {w r : ℕ} {S : Type*}

theorem burstBounds (a t q : ℕ) (vs : List (Word w))
    (ha : a+q ≤ 2^w) (ht : t+q ≤ 2^w) :
    ∀ z ∈ (TeamRecords.readBurst a t q).zipWith TeamRecords.Access.record vs,
      z.address < 2^w ∧ z.tick < 2^w := by
  induction q generalizing a t vs with
  | zero => simp [TeamRecords.readBurst]
  | succ q ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact ⟨by change a < _; omega, by change t < _; omega⟩
      · exact ih (a+1) (t+1) vs (by omega) (by omega) _ h

theorem fetchedBounds (i : Instr w S) (e : Event w) (t : ℕ)
    (fetch : i.action = some e.action) (time : t+(1+e.action.extra) ≤ 2^w) :
    ∀ z ∈ eventFields t e, z.address < 2^w ∧ z.tick < 2^w := by
  obtain ⟨act,vs,bs,sg⟩ := e
  cases i with
  | accept | reject => contradiction
  | localStep n v | choose n =>
    cases fetch
    simp [eventFields,TeamTranscript.Action.accesses]
  | load a n | store a v n =>
    cases fetch
    have htime : t < 2^w := by change t+(1+0) ≤ 2^w at time; omega
    cases vs <;> simp [eventFields,TeamTranscript.Action.accesses,TeamRecords.Access.record,a.isLt,htime]
  | call a q fn n =>
    change (if a.val+q ≤ 2^w then some (.burst a.val q) else none) = some act at fetch
    split at fetch <;> try contradiction
    cases fetch
    change t+(1+q) ≤ 2^w at time
    exact burstBounds a.val t q vs ‹a.val+q ≤ 2^w› (by omega)

/-- Addresses and ticks of every locally admitted execution are represented without
wraparound, including the last word of a burst reaching the top of address space. -/
theorem historyFields_bounds {P : S → Instr w S} {start : S} {t : ℕ} {es : List (Event w)}
    (localRun : Local P start es) (budget : t+RAMBuckets.cost (fun e => e.action.extra) es ≤ 2^w) :
    ∀ z ∈ historyFields t es, z.address < 2^w ∧ z.tick < 2^w := by
  induction es generalizing start t with
  | nil => simp [historyFields]
  | cons e es ih =>
    obtain ⟨fetch,next,_,rest⟩ := localRun
    change t+((1+e.action.extra)+RAMBuckets.cost _ es) ≤ 2^w at budget
    intro z hz
    rcases List.mem_append.mp hz with head | tail
    · exact fetchedBounds (P start) e t fetch (by omega) _ head
    · exact ih rest (t := t+(1+e.action.extra)) (by omega) _ tail

theorem inputFits (a : ℕ) (bs : List Bool) (bound : a+bs.length ≤ 2^w) :
    ∀ z ∈ TeamTapeInputEmit.probes (w+1) a bs, TeamTapeSorting.ProbeFits z := by
  induction bs generalizing a with
  | nil => simp [TeamTapeInputEmit.probes]
  | cons b bs ih =>
    simp only [List.length_cons] at bound
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨TeamTapeSorting.doubledAddress_fits (by omega : a < 2^w), Nat.two_pow_pos _⟩
    · exact ih (a+1) (by omega) _ hz

/-- In any real row, the phase ordinal, address and time all fit the widened word.
The hypothesis on the RAM path applies to the joined blocks at their global tick. -/
theorem rowFields_fit {P : S → Instr w S} {start : S} (input : Fin r → List Bool)
    (blocks : Fin r → List (Event w)) (localRun : Local P start (List.ofFn blocks).flatten)
    (time : 1+RAMBuckets.cost (fun e => e.action.extra) (List.ofFn blocks).flatten ≤ 2^w)
    (header : (List.ofFn input).flatten.length ≤ 2^w) (j : Fin r) :
    ∀ z ∈ rowFields input blocks j, TeamTapeSorting.ProbeFits z := by
  intro z hz
  have hz' := (chronology_perm input blocks).mem_iff.mpr
    (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hz⟩)
  rcases List.mem_append.mp hz' with hi | he
  · exact inputFits 0 _ (by simpa using header) _ hi
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    obtain ⟨ha,ht⟩ := historyFields_bounds localRun time v hv
    exact TeamProbeEmit.probeFits_widenRecord v ha ht

/-- The last bit of each physical input segment stays inside the global header. -/
theorem row_input_size (input : Fin r → List Bool) (header : (List.ofFn input).flatten.length ≤ 2^w)
    (j : Fin r) : 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1) := by
  let xs := List.ofFn input
  have cut := congrArg (fun ys : List (List Bool) => ys.flatten.length)
    (List.take_append_drop (j.val+1) xs)
  rw [List.flatten_append, List.length_append,
    List.take_succ_eq_append_getElem (by simp [xs]),
    List.flatten_append,List.length_append] at cut
  simp only [xs, List.flatten_cons, List.flatten_nil,List.append_nil,List.getElem_ofFn] at cut
  change (TeamTapeInputEmit.rowStart input j + (input j).length) +
    (xs.drop (j.val+1)).flatten.length = xs.flatten.length at cut
  change xs.flatten.length ≤ 2^w at header
  rw [pow_succ]
  omega

theorem historyFields_length (t : ℕ) (es : List (Event w)) :
    (historyFields t es).length ≤ (TeamTranscript.probes Event.action t es).length := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historyFields,TeamTranscript.probes,List.length_append,eventFields,List.length_zipWith]
    exact Nat.add_le_add (Nat.min_le_left ..) (ih _)

/-- One locally charged tick accounts for at most one four-field logical probe. -/
theorem historyFields_length_le (t : ℕ) (es : List (Event w)) :
    (historyFields t es).length ≤ RAMBuckets.cost (fun e => e.action.extra) es :=
  (historyFields_length t es).trans (TeamTranscript.probes_spec Event.action t es).1

theorem pairs_length (xs : List (TeamRecords.Record (Word w))) :
    (xs.flatMap TeamRecords.pair).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,ih]
    change 2+2*xs.length = 2*(xs.length+1); omega

/-- The concrete sorter occupies exactly two slots for each emitted event record. -/
theorem historySlots_length (t : ℕ) (es : List (Event w)) :
    (historySlots t es).length = 2*(historyFields t es).length := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historySlots,TeamEventRecords.historySlots,historyFields,physicalSlots,physicalFields,List.length_append,
      List.length_map,pairs_length,ih,Nat.mul_add]

/-- Input and instruction slots together fit a physical block of eight slots per
logical block tick when the input segment has at most three bits per tick. -/
theorem realRows_length_le (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (H : ℕ) (header : (input j).length ≤ 3*H)
    (cost : RAMBuckets.cost (fun e => e.action.extra) (blocks j) ≤ H) :
    (realRows input blocks j).length ≤ 8*H := by
  simp only [realRows,List.length_append,TeamTapeInputEmit.length_records,historySlots_length]
  have := (historyFields_length_le (1+blockOffset blocks j) (blocks j)).trans cost
  omega

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRoute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMBoundary TeamTapeSorting
open RAMTape.Boundary (recordBytes)

variable {d e w : ℕ}

/-- Comparator suffix in the exact layer/direction/record/bit order inspected by SitePost. -/
def comparisonBits (a : Fields d e w) (v : Word d) : List Bool :=
  (List.ofFn (incidentBits (embedFields a) v)).drop (16*w)

/-- Public size of the comparison payload, in bits. -/
def comparisonSize (d e w : ℕ) : ℕ := 40*2^e*w*(d+1).choose 2

@[simp] theorem comparisonBits_length (a : Fields d e w) (v : Word d) :
    (comparisonBits a v).length = comparisonSize d e w := by
  simp [comparisonBits, width_eq, comparisonSize]

/-- Serialized virtual-block link segment cut from the owner's interior stream. -/
def rowBits (a : Fields d e w) (v : Word d) : List Bool :=
  recordBytes (incoming a v) ++ (recordBytes (outgoing a v) ++ comparisonBits a v)

@[simp] theorem rowBits_length (a : Fields d e w) (v : Word d) :
    (rowBits a v).length = 10*w + comparisonSize d e w := by simp [rowBits]; omega

/-- Consume precisely one virtual block's routing segment. -/
def row (lane : Bool) : FiniteRoutine Port :=
  ((take lane .previous).followedBy (take lane .sent)).followedBy (take lane .comparisons)

/-- All time for the physical field cutters, including formation of their unary counters. -/
def rowTime (w L : ℕ) := 100*w+10*L+31

/-- The source advances, the three post-pass ports receive their bit streams, and all
other stacks keep their exact contents. -/
def routed (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port) : Stacks Port :=
  let prev := recordBytes (incoming a v)
  let sent := recordBytes (outgoing a v)
  let cmp := comparisonBits a v
  let x := putField s lane .previous prev (sent ++ (cmp ++ rest))
  let y := putField x lane .sent sent (cmp ++ rest)
  putField y lane .comparisons cmp rest

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape TeamTapeSorting

/-- Install the existing public-length reader in the parser's scratch bank, directing its
decoded unary output to the comparator size register. -/
def sizePort : TeamTapeInput.Port → Port
  | .cut .incidentCount => .suffixSize
  | p => .entry (.inl p)

/-- Read the next tagged parameter from the still-retained literal prefix. -/
def readSize : FiniteRoutine Port := (TeamTapeInput.readLength .routing).onPorts sizePort

/-- Public binary parameter as it is written on the processor's literal tape. -/
def sizeBits (n d e w : ℕ) : List Bool :=
  Evaluator.InputBank.fieldBits (TeamTapeInput.digits n (comparisonSize d e w))

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionWiresSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open VPVNP BurstRAM RAMLayout RAMTape RAMSerialization RAMBoundary
open TeamTapeSorting (Fields embedFields incoming outgoing)
open TeamTapeInputRoute (comparisonSize comparisonBits rowBits)
open RAMTape.Boundary (recordBytes)

/-- One actual sender for each physical sorting or interblock boundary bit. -/
abbrev SortEdge (d e W : ℕ) :=
  (Fin (2^d-1) × Fin (5*W)) ⊕ (Layer d × (Word d × Fin (blockBits (2^e) W)))

variable {d e W : ℕ}

/-- Unrestricted assignments to precisely the real sorting wires are in bijection with
the two typed families of raw fields, including invalid record tags. -/
def sortEquiv : (SortEdge d e W → Bool) ≃ Fields d e W where
  toFun f := (fun u => (arrayBits 5 W).symm (fun i => f (.inl (u,i))),
    fun l v j => f (.inr (l,v,j)))
  invFun a
    | .inl (u,j) => arrayBits 5 W (a.1 u) j
    | .inr (l,v,j) => a.2 l v j
  left_inv f := by
    funext i; rcases i with ⟨u,j⟩ | ⟨l,v,j⟩
    · change arrayBits 5 W ((arrayBits 5 W).symm _) j = _
      rw [Equiv.apply_symm_apply]
    · rfl
  right_inv a := by
    apply Prod.ext
    · funext u; exact (arrayBits 5 W).symm_apply_apply _
    · rfl

/-- Incoming predecessor and outgoing successor boundary slots, including their zero clamps. -/
def boundarySlot (before : Bool) (v : Word d) (j : Fin (5*W)) : Option (SortEdge d e W) :=
  if before then
    if h : 0 < v.val then some (.inl (⟨v.val-1,by have := v.isLt; omega⟩,j)) else none
  else if h : v.val+1 < 2^d then some (.inl (⟨v.val,by omega⟩,j)) else none

def incidentIndex (i : Fin (comparisonSize d e W)) : Fin (width d (2^e) W) :=
  ⟨16*W+i.val, by rw [width_eq]; exact Nat.add_lt_add_left i.isLt _⟩

/-- Each retained comparator bit refers to the sending site in its physical XOR exchange. -/
def comparisonSlot (v : Word d) (i : Fin (comparisonSize d e W)) : Option (SortEdge d e W) :=
  match (offset d (2^e) W).symm (incidentIndex i) with
  | .inl _ => none
  | .inr (l,dir,j) => some (.inr (l,if dir = 0 then v else l.partner v,j))

/-- Literal slot names for one virtual bank in exactly the order read by the physical
sorter, including the predecessor and successor record fields. -/
def sortSlots (v : Word d) : List (Option (SortEdge d e W)) :=
  List.ofFn (boundarySlot true v) ++ (List.ofFn (boundarySlot false v) ++ List.ofFn (comparisonSlot v))

@[simp] theorem sortSlots_length (v : Word d) :
    (sortSlots v : List (Option (SortEdge d e W))).length = 10*W+comparisonSize d e W := by
  simp [sortSlots]; omega

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteStop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape TeamPrivateFragment TeamSiteChoices
open BurstRAM (Word wordBits)
open TeamRAM (Event)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- A genuine local close, or an invalid halt outside all local close labels. -/
def Outcome (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (pc : Fin p) (label : Loop.Label P Q m g) : Verdict → Prop
  | .accepted => label = .close sg none
  | .handoff => label = .close sg (some pc)
  | .reject => Loop.code P lib label = .halt false ∧ ∀ z live, label ≠ .close z live

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteInverse
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamPrivateFragment TeamSiteChoices TeamSiteEvents SupplyRun
open BurstRAM (Word)
open TeamRAM (Event)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- The final local control either accepts or refuses the next whole instruction,
sending the unmodified live PC in the latter case. -/
def Closed (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (live : Option (Fin p)) : Prop :=
  (live = none ∧ exit P pub s c = .accepted) ∨
    (live = some s.pc ∧ exit P pub s c = .handoff s.pc)

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape

/-- The public metadata remainder saved by the input parser. -/
abbrev metadata : Port := .entry (.inl (.peek .input))
/-- Original public capacity in unary, retained through all record emissions. -/
abbrev bucket : Port := .entry (.inr .bucket)
/-- The sorted input is formed only after all initialization and instruction records have
been appended and the buffer closed. -/
abbrev closedBlock : Port := .entry (.inr (.emit (.buffer .output)))

abbrev tmp := Port.work .tmp

def taggedPorts (lane : Bool) : Option Unit → Port
  | none => metadata
  | some _ => .post lane SitePost.addressPort

def readId (lane : Bool) : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts (taggedPorts lane)

def marks_C164 (src dst : Port) : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => (WordCopy.mapWord tmp dst (fun _ => true) src).followedBy (marks_C164 src dst k)

def block (lane : Bool) : FiniteRoutine Port :=
  if lane then WordCopy.mapWord tmp (.post lane SitePost.blockPort) (fun _ => false) closedBlock
  else SuccessorFields.prependCopy closedBlock (.post lane SitePost.blockPort) tmp

/-- Canonical bytes of the real or padded virtual array. -/
def blockContents (lane : Bool) (real : List Bool) : List Bool :=
  if lane then List.replicate real.length false else real

/-- A fixed virtual-site setup, starting at the tagged index. All sizes are read from
actual stack lengths rather than embedded in the finite control. -/
def geometry (lane : Bool) : FiniteRoutine Port :=
  ((((readId lane).followedBy (marks_C164 widthSource (.post lane SitePost.widthPort) 1)).followedBy
    (marks_C164 (.post lane SitePost.addressPort) (.post lane SitePost.addressWidthPort) 1)).followedBy
      (marks_C164 bucket (.post lane SitePost.slotsPort) 4)).followedBy (block lane)

/-- Exact time of the public setup and record-block staging. -/
def geometryTime (d w H bytes : ℕ) := 8*d + 5*w + 20*H + 5*bytes + 18

/-- Bank after staging the index, geometry tallies and real or empty physical record block. -/
def installed {d : ℕ} (lane : Bool) (w H : ℕ) (v : Word d) (rest : List Bool) (s : Stacks Port) :
    Stacks Port :=
  let a := Function.update (Function.update s metadata rest) (.post lane SitePost.addressPort) (wordBits v)
  let b := Function.update a (.post lane SitePost.widthPort) (List.replicate w true)
  let c := Function.update b (.post lane SitePost.addressWidthPort) (List.replicate d true)
  let f := Function.update c (.post lane SitePost.slotsPort) (List.replicate (4*H) true)
  Function.update f (.post lane SitePost.blockPort) (blockContents lane (s closedBlock))

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteSite
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization RAMBoundary TeamTapeSorting
open RAMTape.Boundary (recordBytes blockBytes)

variable {d e w : ℕ}

/-- Stage one virtual bank, reading its index from the literal and its link bytes from
the interior tape. This is a single physical table shared by all widths and indices. -/
def site (lane : Bool) : FiniteRoutine Port := (geometry lane).followedBy (row lane)

/-- Physical poststate of one complete bank loader. -/
def siteOutput (lane : Bool) (a : Fields d e w) (v : Word d) (tail rest : List Bool)
    (s : Stacks Port) : Stacks Port :=
  routed lane a v rest (installed lane w (2^e) v tail s)

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape TeamTapeSorting RAMSerialization

variable {d e w : ℕ}

/-- The remembered presence bit for the second virtual site. -/
abbrev secondFlag : Port := .work .size

/-- Optional secondary index field, with a physical presence bit at its head. -/
def secondId (v : Option (Word d)) : List Bool :=
  match v with
  | none => [false]
  | some u => true :: Evaluator.InputBank.fieldBits (wordBits u)

/-- The public metadata consumed by all router setup phases. -/
def metadataBits (n e w : ℕ) (v : Word d) (other : Option (Word d)) : List Bool :=
  sizeBits n d e w ++ (Evaluator.InputBank.fieldBits (wordBits v) ++ secondId other)

/-- Real-owner link bits. Absence of a second virtual block consumes no payload. -/
def ownerBits (a : Fields d e w) (v : Word d) (other : Option (Word d)) : List Bool :=
  rowBits a v ++ (other.elim [] (rowBits a))

def flag (b : Bool) : FiniteRoutine Port := .ofRoutine (Routine.push secondFlag b)

def optionalSite : FiniteRoutine Port := .ofRoutine (Routine.popCase metadata
  (Routine.halt false) (flag false).body ((flag true).followedBy (site true)).body)

/-- The fixed one/two-site dispatcher after reading the common suffix size. -/
def dispatch : FiniteRoutine Port := (site false).followedBy optionalSite

/-- The entire fixed loader from binary geometry and raw incident link streams. -/
def loader : FiniteRoutine Port := readSize.followedBy dispatch

/-- Record the optional-site bit and advance the public literal pointer past it. -/
def marked (s : Stacks Port) (b : Bool) (tail : List Bool) : Stacks Port :=
  Function.update (Function.update s metadata tail) secondFlag (b :: s secondFlag)

/-- Result after staging all real-owner virtual blocks. The saved presence bit chooses
exactly the same validation banks later. -/
def ownerOutput (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (tail rest : List Bool) (s : Stacks Port) : Stacks Port :=
  match other with
  | none => marked (siteOutput false a v (false::tail) rest s) false tail
  | some u =>
    let first := siteOutput false a v (true :: (Evaluator.InputBank.fieldBits (wordBits u) ++ tail))
      (rowBits a u ++ rest) s
    siteOutput true a u tail rest (marked first true (Evaluator.InputBank.fieldBits (wordBits u) ++ tail))

/-- One virtual block's total setup time, including arbitrary bytes in the closed array. -/
def siteTime (d e w bytes : ℕ) := geometryTime d w (2^e) bytes + rowTime w (comparisonSize d e w)

/-- Number of virtual banks physically served by an owner. -/
def lanes (other : Option (Word d)) : ℕ := if other.isSome then 2 else 1

/-- Bank with the consumed size field and its decoded tally. -/
def sized (s : Stacks Port) (L : ℕ) (tail : List Bool) : Stacks Port :=
  Function.update (Function.update s metadata tail) .suffixSize (List.replicate L true)

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInputEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine BurstRAM RAMSerialization RAMTape TeamTapeInput

/-- Bit count of the tagged row address and bucket capacity. -/
def setupWidth (w n : ℕ) : ℕ := (2*w+1) + (2*Nat.clog 2 (n+1)+1)

/-- Each processor's setup fields have equal length regardless of their encoded values. -/
theorem length_setupBits (w n start H : ℕ) : (Entry.setupBits w n start H).length = setupWidth w n := by
  simp [Entry.setupBits, TeamTapeInput.digits, Evaluator.InputBank.length_fieldBits, setupWidth]

/-- Public record cursor and buffer parameters followed by the remaining arbitrary bits. -/
def entryTail {a : ℕ} (w n start H : ℕ) (free : Fin a → Bool) : Fin (setupWidth w n+a) → Bool :=
  let bits := Entry.setupBits w n start H ++ List.ofFn free
  fun j => bits[j.val]'(by simp [bits, length_setupBits])

/-- Literal width including the program, both input cuts, record parameters and free bits. -/
def entryLiteral (p : UniversalMachine.Program) (w n a : ℕ) : ℕ :=
  (programPrefix p).length + (cutWidth n+(setupWidth w n+a))

/-- The actual distance between starts of adjacent RAM initialization rows. -/
def entryStride (p : UniversalMachine.Program) (w n a R link : ℕ) : ℕ :=
  2*entryLiteral p w n a + R*link

variable {R r a inner : ℕ} {Edge : Type}

/-- Wiring from which the real signed processor reads all four initialization parameters,
including its globally addressed row start. -/
def entryWiring (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n w H : ℕ)
    (fit : entryStride p w n a R link + inner ≤ n) :
    Wiring R r (cutWidth n + (setupWidth w n + a)) d link inner n Edge :=
  tapeWiring p (fun u j => entryTail w n (j.val*entryStride p w n a R link) H (free u j))
    interior d link n fit

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteVerify
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute.Verify

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization TeamTapeSorting

attribute [local instance] TeamTapeSorting.portDecidableEq

/-- Guard scratch for the two virtual blocks alongside the router's actual stacks. -/
abbrev Port := (Bool × Sorter.Port) ⊕ TeamTapeInputRoute.Port

/-- The canonicality guard and sorter on each lane share the physical bank prepared by
the owner, with disjoint scratch. -/
def lanePort (b : Bool) : TeamTapeSorting.Port → Port
  | .inl k => .inl (b,k)
  | .inr k => .inr (.post b k)

def lanePair (p : Bool × TeamTapeSorting.Port) := lanePort p.1 p.2

abbrev presence : Port := .inr secondFlag
def one := TeamTapeSorting.program.onPorts (lanePort false)
def two := (Lanes.both TeamTapeSorting.program).onPorts lanePair

/-- One closed checker on the primary bank, or two closed checks linked by the accepting
halt of the first. The selector is the actual bit retained by the metadata parser. -/
def terminal : FiniteRoutine Port := .ofRoutine
  (Routine.popCase presence (Routine.halt false) one.body two.body)

variable {d e w : ℕ}

/-- Local message formatting and memory consistency at one virtual block. -/
def valid (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (x : ℕ → Option (WordRecord w)) (v : Word d) : Prop :=
  FormatAt hw hc a v ∧ MemoryAt (memory hw hc a) v (RAMSort.block (2+e) v.val (wire x))

/-- The conjunction of the checks on precisely the virtual blocks of the real owner. -/
def ownerValid (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (x : ℕ → Option (WordRecord w)) (v : Word d) (other : Option (Word d)) : Prop :=
  valid hw hc a x v ∧ ∀ u, other = some u → valid hw hc a x u

end TeamTapeInputRoute.Verify

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteProcessor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute.Verify

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization TeamTapeSorting

attribute [local instance] TeamTapeSorting.portDecidableEq

/-- Stage all of the owner's virtual banks, then use the actual saved flag to run the
correct number of complete physical sorters. -/
def processor : FiniteRoutine Port := (loader.onPorts Sum.inr).followedBy terminal

/-- The processor's two canonicality guard workspaces start empty, alongside the real
parser and closed record-buffer stacks. -/
def initial (s : Stacks TeamTapeInputRoute.Port) : Stacks Port := Sum.elim (fun _ => []) s

variable {d e w : ℕ}

end TeamTapeInputRoute.Verify

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionWires
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open VPVNP BurstRAM RAMLayout RAMTape TeamTapeInputRoute
open TeamTapeSorting (Fields)

/-- One word for the program counter and one for the cumulative clock in addition to the
register file; the separate status bit canonically encodes an accepted halt. -/
abbrev frameWidth (k w : ℕ) := 1+(k+2)*w

/-- Interior edge names of one team. The actual RAM width and physical sort word width
are separate parameters, allowing an extra address-phase bit in the sorter. -/
abbrev Edge (r k w e W : ℕ) :=
  (Fin (r-1) × Fin (frameWidth k w)) ⊕ SortEdge (Nat.clog 2 r) e W

variable {r k w e W : ℕ}

/-- All raw shared bits, without duplicate endpoint copies, are in bijection with the
raw register frames and the sorter fields. -/
def edgeEquiv : (Edge r k w e W → Bool) ≃
    (Fin (r-1) → Fin (frameWidth k w) → Bool) × Fields (Nat.clog 2 r) e W :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    ((Equiv.curry _ _ _).prodCongr sortEquiv)

/-- Primary virtual index of a real processor. -/
def primary (j : Fin r) : Word (Nat.clog 2 r) := j.castLE (Nat.le_pow_clog (by decide) r)

/-- At most one additional padded virtual index belongs to the same real owner. -/
def secondary (j : Fin r) : Option (Word (Nat.clog 2 r)) :=
  if h : j.val+r < 2^Nat.clog 2 r then some ⟨j.val+r,h⟩ else none

/-- All virtual blocks are assigned once, under the same owner map as the Batcher verifier. -/
theorem owned_iff (hr : 0 < r) (j : Fin r) (v : Word (Nat.clog 2 r)) :
    TeamSorting.owner hr v = j ↔ v = primary j ∨ secondary j = some v := by
  by_cases hv : v.val < r
  · simp only [TeamSorting.owner,dite_eq_left hv]
    constructor
    · intro h; left; apply Fin.ext; exact congrArg (Fin.val (n := r)) h
    · rintro (rfl|he)
      · rfl
      · unfold secondary at he
        split at he
        · cases he; change j.val+r < r at hv; omega
        · contradiction
  · simp only [TeamSorting.owner,dite_eq_right hv]
    constructor
    · intro h
      have he := congrArg Fin.val h
      change v.val-r = j.val at he
      have add : j.val+r = v.val := by omega
      right; simp [secondary,add,v.isLt]
    · rintro (rfl|he)
      · exact (hv j.isLt).elim
      · unfold secondary at he
        split at he
        · cases he; apply Fin.ext; change j.val+r-r = j.val; omega
        · contradiction

/-- Existing boundary index for a received or transmitted register frame. At either
missing endpoint the physical processor obtains no interior bytes from this field. -/
def frameIndex (receive : Bool) (j : Fin r) : Option (Fin (r-1)) :=
  if receive then
    if h : 0 < j.val then some ⟨j.val-1,by have := j.isLt; omega⟩ else none
  else if h : j.val+1 < r then some ⟨j.val,by omega⟩ else none

/-- The frame received by processor `j+1` is exactly the frame sent by processor `j`. -/
theorem adjacent_frame (j : Fin (r-1)) :
    frameIndex false (⟨j.val, by have := j.isLt; omega⟩ : Fin r) =
      frameIndex true ⟨j.val+1,by have := j.isLt; omega⟩ := by
  have hj := j.isLt
  simp [frameIndex,show j.val+1 < r by omega]

/-- Shared bit positions of one existing register frame, or no positions at an absent
boundary. -/
def frameSlots (receive : Bool) (j : Fin r) : List (Option (Edge r k w e W)) :=
  (frameIndex receive j).elim [] (fun i => List.ofFn (fun t => some (.inl (i,t))))

/-- Read a sender-indexed raw register frame at one real site. -/
def frameInput (fs : Fin (r-1) → Fin (frameWidth k w) → Bool) (receive : Bool) (j : Fin r) : List Bool :=
  (frameIndex receive j).elim [] (fun i => List.ofFn (fs i))

/-- Interior fields before padding, in physical read order for the site compiler. -/
def activeSlots (j : Fin r) : List (Option (Edge r k w e W)) :=
  frameSlots true j ++ frameSlots false j ++
    ((sortSlots (primary j)) ++ (secondary j).elim [] sortSlots).map (Option.map Sum.inr)

/-- Fixed common number of interior positions sufficient for every real processor. -/
def innerWidth (r k w e W : ℕ) :=
  2*frameWidth k w + 2*(10*W + comparisonSize (Nat.clog 2 r) e W)

/-- The interior layout argument to the actual `Diagonal.Layout.slots`. Reading beyond the
active local fields supplies only pinned zeros. -/
def ownerSlots (j : Fin r) (i : Fin (innerWidth r k w e W)) : Option (Edge r k w e W) :=
  ((activeSlots j)[i.val]?).join

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionWireChecks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open VPVNP BurstRAM RAMTape RAMSerialization
open TeamTapeSorting TeamTapeInputRoute.Verify
open scoped Classical
attribute [local instance] TeamTapeSorting.portDecidableEq

variable {r k w e W : ℕ}

/-- Checking the primary and all present padding blocks on their real owners is exactly
checking every virtual block once. -/
theorem allOwners_iff (hr : 0 < r) (hw : 2 ≤ W) (hc : 2^(Nat.clog 2 r)*2^e < 2^W)
    (a : Fields (Nat.clog 2 r) e W) (x : ℕ → Option (WordRecord W)) :
    (∀ j : Fin r, ownerValid hw hc a x (primary j) (secondary j)) ↔
      ∀ v, valid hw hc a x v := by
  constructor
  · intro checks v
    let j := TeamSorting.owner hr v
    rcases (owned_iff hr j v).mp rfl with h | h
    · rw [h]; exact (checks j).1
    · exact (checks j).2 v h
  · intro checks j; exact ⟨checks _,fun v _ => checks v⟩

/-- Fixed-length canonical shared register assignment, retaining every bit of each
internal successor frame. -/
def frameAssignment (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (j : Fin (r-1))
    (i : Fin (frameWidth k w)) : Bool := (frames j).bits[i.val]'((frames j).bits_length.symm ▸ i.isLt)

/-- Every real successor frame is read in its original bit order, with no unused bits. -/
theorem frameAssignment_bits (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (j : Fin (r-1)) :
    List.ofFn (frameAssignment frames j) = (frames j).bits := by
  apply List.ext_getElem
  · simp [frameWidth,TeamTapeHandoff.Frame.bits_length]
  · intro i hi hj; rw [List.getElem_ofFn]; rfl

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyMemory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamEventRecords
open BurstRAM (Word Memory)
open TeamProbeEmit (widen widenRecord widenAccess)
open TeamContraction.Wires TeamTapeSorting TeamTapeInputRoute.Verify
variable {w r k e : ℕ}

/-- All input words in chronological address order, including each processor's program
prefix and exterior pins. -/
def inputMemory (w : ℕ) (input : Fin r → List Bool) : Memory w :=
  let bits := (List.ofFn input).flatten
  RAMMemory.initialMemory bits.length (TeamTapeInputEmit.headerWord w bits)

/-- Actual native access sequence, zero-extended onto the doubled-phase sorter. -/
def actions (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    List (TeamRecords.Access (Word (w+1))) :=
  let bits := (List.ofFn input).flatten
  (TeamTranscript.accesses Event.action bits.length (TeamTapeInputEmit.headerWord w bits)
    (List.ofFn blocks).flatten).map widenAccess

theorem widen_probes (hw : 0 < w) (a : ℕ) (bits : List Bool) :
    (TeamTapeInputEmit.probes w a bits).map widenRecord = TeamTapeInputEmit.probes (w+1) a bits := by
  have hh : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  have one (b : Bool) : widen (TeamTapeInputEmit.word w b.toNat) = TeamTapeInputEmit.word (w+1) b.toNat := by
    apply Fin.ext
    change b.toNat % 2^w = b.toNat % 2^(w+1)
    rw [Nat.mod_eq_of_lt (by have := b.toNat_le; omega), Nat.mod_eq_of_lt (by have := b.toNat_le; rw [pow_succ]; omega)]
  induction bits generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [TeamTapeInputEmit.probes,List.map_cons,ih]
    exact congrArg (· :: TeamTapeInputEmit.probes (w+1) (a+1) bs)
      (show widenRecord (TeamTapeInputEmit.probe w a b) = TeamTapeInputEmit.probe (w+1) a b from
        by exact congrArg (TeamRecords.Record.mk a 0 (0 : Word (w+1))) (one b))

theorem chronological (hw : 0 < w) (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    chronology input blocks =
      ((TeamTapeInputEmit.probes w 0 (List.ofFn input).flatten) ++ historyFields 1 (List.ofFn blocks).flatten).map widenRecord := by
  simp only [chronology,List.map_append,widen_probes hw]

/-- Every emitted field is an admissible claim for its own native access. The times of
the claims are exactly the ordered logical times, including all time-zero writes. -/
theorem chronology_spec {S : Type*} (hw : 0 < w) (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    {P : S → Instr w S} {s : S} (loc : Local P s (List.ofFn blocks).flatten) :
    TeamRecords.Matches (actions input blocks) (chronology input blocks) ∧ TeamRecords.Timed (actions input blocks) := by
  let bits := (List.ofFn input).flatten
  let es := (List.ofFn blocks).flatten
  let h := TeamTapeInputEmit.headerWord w bits
  rw [chronological hw, actions]
  refine ⟨TeamProbeEmit.matches_widen ?_,(TeamProbeEmit.timed_widen_iff _).mpr (TeamTranscript.accesses_timed ..)⟩
  change TeamRecords.Matches (TeamRecords.initialization bits.length h ++ TeamTranscript.probes Event.action 1 es) _
  rw [TeamTapeInputEmit.probes_initialization]
  exact List.rel_append (TeamRecords.matches_transcript ..) (history_spec 1 es (arity_of_local loc)).1

/-- A full widened transcript agrees with the proposed physical fields exactly when
the register path used the actual RAM words initialized by the real raw input. -/
theorem chronology_eq_transcript_iff {S : Type*} (hw : 0 < w) (input : Fin r → List Bool)
    (blocks : Fin r → List (Event w)) {P : S → Instr w S} {s : S}
    (loc : Local P s (List.ofFn blocks).flatten) :
    chronology input blocks = TeamRecords.transcript (fun _ => 0) (actions input blocks) ↔
      Correct (inputMemory w input) (List.ofFn blocks).flatten := by
  let bits := (List.ofFn input).flatten
  let es := (List.ofFn blocks).flatten
  let h := TeamTapeInputEmit.headerWord w bits
  rw [chronological hw,actions,TeamProbeEmit.widen_transcript_iff,TeamTranscript.accesses,
    TeamTapeInputEmit.probes_initialization,TeamRecords.transcript_initialization]
  have start := TeamRecords.transcript_initialization bits.length h []
  simp only [List.append_nil,TeamRecords.transcript] at start
  rw [start,List.append_right_inj]
  exact history_eq_transcript_iff loc _ _

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyLinks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP BurstRAM RAMTape RAMLayout RAMMemory RAMSerialization RAMSort RAMBoundary
open TeamContraction.Wires TeamTapeSorting TeamTapeInputRoute.Verify
open scoped Classical

variable {r k w e W : ℕ}

/-- The actual canonical transmitted bits for a fixed array of emitted words and the
computed register frames at the internal real-site boundaries. -/
def canonicalLinks (hw : 2 ≤ W) (frames : Fin (r-1) → TeamTapeHandoff.Frame w k)
    (x : ℕ → Option (WordRecord W)) : Edge r k w e W → Bool :=
  edgeEquiv.symm (frameAssignment frames,
    encodeFields hw (actualMemoryMessages (2+e) (Nat.clog 2 r) (wire x)) (actualFits x))

/-- For each individual raw interior assignment, acceptance at every real owner forces
the native memory history and every canonical register and sorting bit. Conversely
those canonical bits pass all local checks whenever the guesses are the native history. -/
theorem valid_links_iff (hr : 0 < r) (hw : 2 ≤ W) (hc : 2^(Nat.clog 2 r)*2^e < 2^W)
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (x : ℕ → Option (WordRecord W))
    {es : List (TeamRecords.Access (Word W))} {rs : List (TeamRecords.Record (Word W))}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : (rs.flatMap TeamRecords.pair).Perm (occupied ((2+e)+Nat.clog 2 r) x))
    (links : Edge r k w e W → Bool) :
    ((∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
      ∀ j, ownerValid hw hc (edgeEquiv links).2 x (primary j) (secondary j)) ↔
      links = canonicalLinks hw frames x ∧ rs = TeamRecords.transcript (fun _ => 0) es := by
  let m := actualMemoryMessages (2+e) (Nat.clog 2 r) (wire x)
  have hf : m.FitsWord := actualFits x
  rw [allOwners_iff hr]
  simp only [valid,forall_and]
  rw [pairedMemory_iff_transcript x _ he ht hp]
  constructor
  · rintro ⟨f,fmt,mem,history⟩
    refine ⟨edgeEquiv.injective ?_,history⟩
    rw [canonicalLinks,Equiv.apply_symm_apply]
    apply Prod.ext
    · funext j; exact List.ofFn_injective ((f j).trans (frameAssignment_bits frames j).symm)
    · exact fields_eq_encode hw hc _ m hf fmt mem
  · rintro ⟨rfl,hist⟩
    simp only [canonicalLinks,Equiv.apply_symm_apply]
    exact ⟨frameAssignment_bits frames,format_encode hw hc m hf,memory_encode hw hc m hf,hist⟩

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyInterior
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamContraction.Wires TeamTapeSorting TeamTapeInputRoute.Verify
open BurstRAM (Word Memory)
variable {w r k e : ℕ}

/-- The actual globally addressed physical sorting array of the emitted processor rows. -/
def array (e : ℕ) (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :=
  rowInput e (padRows (realRows input blocks))

theorem occupied_perm (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (hi : ∀ j, 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1))
    (hf : ∀ j, ∀ z ∈ rowFields input blocks j, ProbeFits z)
    (size : ∀ j, (realRows input blocks j).length ≤ 4*2^e) :
    ((chronology input blocks).flatMap TeamRecords.pair).Perm
      (occupied ((2+e)+Nat.clog 2 r) (array e input blocks)) := by
  have cap (v) : (padRows (realRows input blocks) v).length ≤ 4*2^e := by
    by_cases h : v.val < r
    · simpa [padRows,h] using size ⟨v.val,h⟩
    · simp [padRows,h]
  have decode (j) : (realRows input blocks j).map WordRecord.record =
      (rowFields input blocks j).flatMap TeamRecords.pair := by
    rw [realRows_eq_packRow _ _ j (hi j) (hf j),packRow_decode]
  rw [array,occupied_rowInput _ cap,flatten_padRows,List.map_flatten]
  have flat : ((List.ofFn (rowFields input blocks)).flatten.flatMap TeamRecords.pair) =
      ((List.ofFn (realRows input blocks)).map (List.map WordRecord.record)).flatten := by
    simp only [List.flatMap_def,List.map_flatten,List.map_ofFn,Function.comp_def,decode,List.flatten_flatten]
  rw [←flat]
  exact (chronology_perm input blocks).flatMap fun _ _ => .refl _

/-- The predicate tested at all real owners for the physically shared edges of one
team, including the possible second virtual block. -/
def OwnerChecks (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1))
    (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (links : Edge r k w e (w+1) → Bool) : Prop :=
  (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
    ∀ j, ownerValid hw hc (edgeEquiv links).2 (array e input blocks) (primary j) (secondary j)

/-- For an arbitrary assignment, the real owner checks determine *every* interior
bit and recover precisely the true native computation. The bounds are on the original
word clock and the actual inputs and emitted buffers. -/
theorem ownerChecks_iff_execute {S : Type*} (hr : 0 < r) (hw : 2 ≤ w+1)
    (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1)) (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (links : Edge r k w e (w+1) → Bool)
    {P : S → Instr w S} {s : S} (loc : Local P s (List.ofFn blocks).flatten)
    (time : 1+RAMBuckets.cost (fun z => z.action.extra) (List.ofFn blocks).flatten ≤ 2^w)
    (header : (List.ofFn input).flatten.length ≤ 2^w)
    (size : ∀ j, (realRows input blocks j).length ≤ 4*2^e) :
    OwnerChecks hw hc input blocks frames links ↔
      links = canonicalLinks hw frames (array e input blocks) ∧
      execute P s (inputMemory w input) ((List.ofFn blocks).flatten.map Event.choices) = some (List.ofFn blocks).flatten := by
  have positive : 0 < w := by omega
  obtain ⟨hm,ht⟩ := chronology_spec positive input blocks loc
  have perm := occupied_perm input blocks (row_input_size input header)
    (rowFields_fit input blocks loc time header) size
  rw [OwnerChecks,valid_links_iff hr hw hc frames _ hm ht perm links,
    chronology_eq_transcript_iff positive input blocks loc,execute_iff]
  tauto

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyHandoff
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamContraction.Wires TeamTapeHandoff
open BurstRAM (Word)
open TeamSite.Endpoint (closeMode)

variable {r k w : ℕ}

/-- The internal array consists of the non-final real processor outputs in index order. -/
def internalFrames (out : Fin r → Frame w k) (i : Fin (r-1)) : Frame w k :=
  out ⟨i.val,by have := i.isLt; omega⟩

/-- Register-link readout at the incoming and outgoing checks of the actual processors,
with the program's public first frame taking the place of a missing predecessor. -/
structure FrameChecks (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (input out : Fin r → Frame w k) : Prop where
  /-- Public first-processor state. -/
  initial : ∀ j, j.val = 0 → input j = first
  /-- Decoded canonical predecessor at each real internal boundary. -/
  received : ∀ j, 0 < j.val → (input j).bits = frameInput raw true j
  /-- Actual transmitted canonical output at each real internal boundary. -/
  sent : ∀ j, j.val+1 < r → (out j).bits = frameInput raw false j

/-- Raw slot agreement forces exact equality of the two neighboring typed frames. -/
theorem FrameChecks.adjacent {raw first input out} (checks : FrameChecks (r := r) (k := k) (w := w)
    raw first input out) (i j : Fin r) (h : j.val = i.val+1) : input j = out i := by
  have hi := i.isLt
  have hj := j.isLt
  let b : Fin (r-1) := ⟨i.val,by omega⟩
  have ei : i = ⟨b.val,by have := b.isLt; omega⟩ := rfl
  have ej : j = ⟨b.val+1,by have := b.isLt; omega⟩ := Fin.ext h
  have same := adjacent_frame b
  rw [← ei,← ej] at same
  apply Frame.bits_injective
  rw [checks.received _ (by omega),checks.sent _ (by omega),frameInput,frameInput,same]

/-- Internal output bits uniquely determine every actual raw frame wire, even when the
first processor also happens to be the final processor. -/
theorem FrameChecks.assignment {raw first input out} (checks : FrameChecks (r := r) (k := k) (w := w)
    raw first input out) : raw = frameAssignment (internalFrames out) := by
  funext i
  apply List.ofFn_injective
  rw [frameAssignment_bits]
  let j : Fin r := ⟨i.val,by have := i.isLt; omega⟩
  have hj : j.val+1 < r := by have := i.isLt; dsimp [j]; omega
  have he := checks.sent j hj
  simpa [frameInput,frameIndex,j,internalFrames,show i.val+1 < r from hj] using he.symm

/-- Input to site zero is public; later sites receive the exact preceding native output. -/
def predecessor (first : Frame w k) (out : Fin r → Frame w k) (j : Fin r) : Frame w k :=
  if h : 0 < j.val then out ⟨j.val-1,by have := j.isLt; omega⟩ else first

/-- Conversely, the native frames fill the true handoff wires once and pass the receiver
and sender tests at every endpoint. -/
theorem native_frame_checks (first : Frame w k) (out : Fin r → Frame w k) :
    FrameChecks (frameAssignment (internalFrames out)) first (predecessor first out) out := by
  constructor
  · intro j h; simp [predecessor,h]
  · intro j h; simp [predecessor,frameInput,frameIndex,h,frameAssignment_bits,internalFrames]
  · intro j h; simp [frameInput,frameIndex,h,frameAssignment_bits,internalFrames]

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEndpointArray
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP BurstRAM TeamTapeHandoff TeamSiteConsistency

variable {w p r k a teams : ℕ}

theorem endpoint_indices (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (teams : ℕ) (first : Frame w r)
    (input out : Fin teams → Frame w r) (blocks : Fin teams → List (TeamRAM.Event w))
    (head : ∀ j, j.val = 0 → input j = first)
    (adj : ∀ i j, j.val = i.val+1 → input j = out i) :
    EndpointRows P pub lib H limit cap first (List.ofFn blocks) (List.ofFn out) ↔
      ∀ j, EndpointRow P pub lib H limit cap (input j) (blocks j) (out j) := by
  induction teams generalizing first with
  | zero => simp [EndpointRows]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,EndpointRows,Fin.forall_fin_succ,head 0 rfl]
    apply and_congr_right
    intro _
    apply ih (out 0) (fun j => input j.succ) (fun j => out j.succ) (fun j => blocks j.succ)
    · intro j h; apply adj 0 j.succ; simp [h]
    · intro i j h; apply adj i.succ j.succ; simp [h]

/-- The complete native-PC handoff schedule is precisely the family of independently
checked processor rows, with their actual shared predecessor words. -/
theorem endpointRows_iff_pointwise (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (first : Frame w r)
    (blocks : Fin teams → List (TeamRAM.Event w)) (out : Fin teams → Frame w r) :
    EndpointRows P pub lib H limit cap first (List.ofFn blocks) (List.ofFn out) ↔
      ∀ j, EndpointRow P pub lib H limit cap (predecessor first out j) (blocks j) (out j) :=
  let checked := native_frame_checks first out
  endpoint_indices P pub lib H limit cap teams first _ out blocks checked.initial checked.adjacent

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTraversal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteTraversal

open TeamTapeHandoff TeamContraction.Wires TeamSiteConsistency

variable {r k w : ℕ} {A : Type*}

/-- The first site uses the public frame, all others see its predecessor's exact bits. -/
def Reads (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k) (j : Fin r) (f : Frame w k) : Prop :=
  if j.val = 0 then f = first else f.bits = frameInput raw true j

/-- A nonfinal sender checks its outgoing bits; the final site instead checks acceptance. -/
def Writes (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (j : Fin r) (f : Frame w k) : Prop :=
  if j.val+1 < r then f.bits = frameInput raw false j else f.halted = true

noncomputable def readCanonical (xs : List Bool) : Frame w k := by
  classical
  exact if h : ∃ f : Frame w k, f.bits = xs then h.choose else .accepted 0

noncomputable def inputFrame (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (j : Fin r) : Frame w k := if j.val=0 then first else readCanonical (frameInput raw true j)

end TeamSiteTraversal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Layout

open VPVNP BurstRAM RAMTape

variable {r k d w : ℕ}

/-- Physical port families of the entire processor, including both virtual sorting lanes. -/
inductive Port (r k d : ℕ) where
  | route (p : TeamTapeInputRoute.Verify.Port)
  | work (p : TeamSite.Port r k d)
  | incoming | outgoing | width | tag | pc | tmp | payload
  | frameWidth | unused
  deriving DecidableEq, Fintype

/-- Parser, initialization emitter and physical routing bank. -/
abbrev entry (p : TeamTapeInput.Entry.Port) : Port r k d := .route (.inr (.entry p))

/-- All initialized and runtime probe records share these exact stacks. -/
abbrev buffer (p : RecordBuffer.Port) : Port r k d := entry (.inr (.emit (.buffer p)))

/-- RAM simulation uses the input parser's buffer and separate registers everywhere else. -/
def site : TeamSite.Port r k d → Port r k d
  | .burst (.probe (.buffer p)) => buffer p
  | p => .work p

/-- The physical stream at the beginning of the local input tape. -/
abbrev input : Port r k d := entry (.inl (.cut .input))

/-- Remainder of the public literal before the exterior inputs and pin positions. -/
abbrev metadata : Port r k d := .route (.inr TeamTapeInputRoute.metadata)

/-- The unmodified team interior segment cut from the raw input. -/
abbrev incident : Port r k d := .route (.inr TeamTapeInputRoute.source)

/-- The eight words initialize the block and global caps, burst cap, persistent zero
registers, and the three literal meter registers. All belong to the pinned public prefix. -/
def headerWords (H limit max : Word w) : Fin 8 → Word w := ![H,limit,max,0,0,0,1,0]

/-- RAM parameters followed by the startup controller's public constants. -/
def parameters (pub : Fin k → Word w) (H limit max : Word w) : Fin (k+8) → Word w :=
  Fin.append pub (headerWords H limit max)

def clockPort (p : TeamLocalClock.Port r k) : Port r k d := .work (.clock p)

def headerPort : Fin 8 → Port r k d :=
  ![clockPort (.meter (.reg 0)),clockPort (.meter (.reg 1)),clockPort .maxBurst,
    clockPort (.isa .persistent),clockPort (.meter .persistent),clockPort (.meter (.reg 3)),
    clockPort (.meter (.reg 4)),clockPort (.meter (.reg 5))]

/-- Physical destinations of all the words read by the fixed startup routine. -/
def paramPort : Fin (k+8) → Port r k d :=
  Fin.append (fun i => clockPort (.isa (.pub i))) headerPort

/-- One physical installation of the literal-word decoder. -/
def publicPort : TeamPublicStartup.Port (k+8) → Port r k d
  | .inl p => entry p
  | .inr (.pub i) => paramPort i
  | .inr .input => .unused
  | .inr .width => .width
  | .inr .tmp => .tmp

def backHeader (p : TeamLocalClock.Port r k) : Option (Fin (k+8)) :=
  match p with
  | .isa (.pub i) => some (i.castAdd 8)
  | .meter (.reg i) => some ((![0,1,0,5,6,7] i : Fin 8).natAdd k)
  | .maxBurst => some ((2 : Fin 8).natAdd k)
  | .isa .persistent => some ((3 : Fin 8).natAdd k)
  | .meter .persistent => some ((4 : Fin 8).natAdd k)
  | _ => none

end TeamSite.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteLayoutFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Layout

open VPVNP BurstRAM RAMTape

variable {r k d w : ℕ}

/-- One tag and one word each for the PC, the registers, and the elapsed clock. -/
def frameSize (r w : ℕ) := 1+(r+2)*w

local notation "P" => Port r k d

def marks : ℕ → FiniteRoutine P
  | 0 => .ofRoutine { entry := (), code := fun _ => .push .frameWidth true none }
  | n+1 => (WordCopy.mapWord .tmp .frameWidth (fun _ => true) .width).followedBy (marks n)

/-- Prepare a reusable unary frame width from the measured logical word width. -/
def frameMarks : FiniteRoutine P := marks (r+2)

/-- Whether a physical frame is supplied as public initialization, predecessor data,
or a candidate successor. -/
inductive FrameSource | literal | previous | next
  deriving DecidableEq

/-- The physical field supplying this frame. -/
def FrameSource.source : FrameSource → P
  | .literal => metadata
  | .previous | .next => incident

/-- The endpoint checker consumes predecessor and successor data on distinct stacks. -/
def FrameSource.dest : FrameSource → P
  | .literal | .previous => .incoming
  | .next => .outgoing

def wordPorts (f : FrameSource) : SuccessorFields.WordPort → P
  | .input => f.source
  | .width => .frameWidth
  | .tmp => .tmp
  | .out => f.dest

/-- Consume exactly one fixed-size raw frame. Its tags and canonicality are checked by the
endpoint machine after extraction. -/
def takeFrame (f : FrameSource) : FiniteRoutine P :=
  FiniteRoutine.ofStackCode SuccessorFields.wordCode (wordPorts f) .collect (fun q => decide (q = .done))

end TeamSite.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g d : ℕ}

/-- The processor endpoint sees the initializer's record buffer through its normal RAM ports. -/
def endpoint : Endpoint.Port r k d → Layout.Port r k d
  | .site p => site p
  | .incoming => .incoming
  | .outgoing => .outgoing
  | .width => .width
  | .tag => .tag
  | .pc => .pc
  | .tmp => .tmp
  | .payload => .payload

/-- The source of the incoming frame at the given role. -/
abbrev incomingSource (first : Bool) := if first then FrameSource.literal else FrameSource.previous

/-- Every phase and every branch label is independent of the word width and input length. -/
inductive Label (P : TeamOpcode.Program p r k a) (Q : Type) (m g : ℕ) where
  | beginSetup (q : TeamTapeInput.Entry.program.State)
  | parameters (q : (TeamPublicStartup.program (k+8)).State)
  | measure (q : (frameMarks (r := r) (k := k) (d := m*g)).State)
  | first
  | last (first : Bool)
  | incoming (first last : Bool) (q : (takeFrame (r := r) (k := k) (d := m*g) (incomingSource first)).State)
  | outgoing (q : (takeFrame (r := r) (k := k) (d := m*g) .next).State)
  | block (q : Endpoint.Label P Q m g)
  | close (sign : Option Bool) (q : RecordBuffer.close.State)
  | sort (sign : Option Bool) (q : Option TeamTapeInputRoute.Verify.processor.State)
  | reject

noncomputable instance (P : TeamOpcode.Program p r k a) [Fintype Q] : Fintype (Label P Q m g) := derive_fintype% _

/-- Enter the shared predecessor decoder even on the first site, where the decoded
frame comes from the fixed literal. -/
def beginBlock {P : TeamOpcode.Program p r k a} (last : Bool) : Label P Q m g :=
  .block (.startup last (TeamLocalClock.Startup.entry p r))

/-- After ingress the last owner begins its block directly. Other owners read the outgoing link. -/
def afterReceive {P : TeamOpcode.Program p r k a} (last : Bool) : Label P Q m g :=
  if last then beginBlock true else .outgoing (takeFrame .next).body.entry

/-- A legitimate zero-weight path still executes the physical verifier to its terminal
label. At its accepting sorter row the universal coefficient receives zero. -/
def withWeight {K S : Type} (sg : Option Bool) (C : StackCode K S) : StackCode K S :=
  fun q => match C q with
  | .halt valid => .halt (valid && sg.isSome)
  | op => op

/-- Fixed finite table of the complete local processor. Every sign is read from the
path's actual endpoint result and carried to both physical sorting lanes. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    StackCode (Layout.Port r k (m*g)) (Label P Q m g)
  | .beginSetup q => (TeamTapeInput.Entry.program.body.code q).rename entry
      (fun z => z.elim (.parameters (TeamPublicStartup.program (k+8)).body.entry) .beginSetup)
  | .parameters q => ((TeamPublicStartup.program (k+8)).body.code q).rename publicPort
      (fun z => z.elim (.measure frameMarks.body.entry) .parameters)
  | .measure q => (frameMarks.body.code q).rename id (fun z => z.elim .first .measure)
  | .first => .pop metadata (fun b => b.elim .reject .last)
  | .last first => .pop metadata (fun b => b.elim .reject (fun last =>
      .incoming first last (takeFrame (incomingSource first)).body.entry))
  | .incoming first last q => ((takeFrame (incomingSource first)).body.code q).rename id
      (fun z => z.elim (afterReceive last) (.incoming first last))
  | .outgoing q => ((takeFrame FrameSource.next).body.code q).rename id
      (fun z => z.elim (beginBlock false) .outgoing)
  | .block (.done sg) => .goto (.close sg RecordBuffer.close.body.entry)
  | .block q => (Endpoint.code P lib q).rename endpoint .block
  | .close b q => (RecordBuffer.close.body.code q).rename buffer
      (fun z => z.elim (.sort b (some TeamTapeInputRoute.Verify.processor.body.entry)) (.close b))
  | .sort b q => (withWeight b TeamTapeInputRoute.Verify.processor.body.standalone q).rename Layout.Port.route (.sort b)
  | .reject => .halt false

/-- The only successful halts lie in the final sorter. Each retains the accumulated sign. -/
def negative {P : TeamOpcode.Program p r k a} : Label P Q m g → Bool
  | .sort b _ => b.getD false
  | _ => false

/-- The raw initialization routine always executes first. -/
def start {P : TeamOpcode.Program p r k a} : Label P Q m g := .beginSetup TeamTapeInput.Entry.program.body.entry

/-- Signed universal tape program carried by the physical literal itself. -/
noncomputable def machine [Fintype Q] (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    UniversalMachine.Program := TeamClocked.machine input 36 (code P lib) negative start

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamTapeHandoff
open Wires

variable {k reg w r : ℕ}

/-- Prefix consumed after the four startup fields. At the first real processor the
canonical initial frame is supplied by the literal itself. The routing metadata follows. -/
def sitePrefix (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) : List Bool :=
  TeamPublicWords.bytes (TeamSite.Layout.parameters pub H limit burst) ++
    [decide (j.val = 0), decide (j.val+1 = r)] ++
    (if j.val = 0 then start.bits else []) ++
    TeamTapeInputRoute.metadataBits n e (w+1) (primary j) (secondary j)

/-- A single public length suffices for all site prefixes, including the optional
initial frame and both possible virtual indices. -/
def prefixCapacity (r k reg w n : ℕ) : ℕ :=
  (k+8)*w + 2 + frameWidth reg w + (2*Nat.clog 2 (n+1)+1) + 2*(2*Nat.clog 2 r+1)+1

/-- The optional frame and optional secondary row each fit in their declared reservation. -/
theorem sitePrefix_length_le (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) :
    (sitePrefix pub H limit burst start j e n).length ≤ prefixCapacity r k reg w n := by
  cases h : secondary j <;> by_cases hj : j.val = 0 <;>
    simp [sitePrefix, prefixCapacity, TeamPublicWords.bytes_length, frameWidth,
      TeamTapeInputRoute.metadataBits, TeamTapeInputRoute.sizeBits, TeamTapeInputRoute.secondId,
      TeamTapeInput.digits, Evaluator.InputBank.length_fieldBits, h, hj, Frame.bits_length] <;> omega

/-- Every processor puts its independent advice bit at the same literal offset, after
all startup data. Remaining arbitrary literal bits follow this designated position. -/
def payload {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) : List Bool :=
  let pref := sitePrefix pub H limit burst start j e n
  pref ++ List.replicate (prefixCapacity r k reg w n - pref.length) false ++ [advice] ++ List.ofFn free

/-- The bit reservation and arbitrary free suffix give one common literal width. -/
theorem payload_length {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    (payload pub H limit burst start j e n advice free).length = prefixCapacity r k reg w n+1+a := by
  have h := sitePrefix_length_le pub H limit burst start j e n
  simp [payload]
  omega

/-- The exactly sized input to the four-field constructor `entryWiring`. -/
def payloadBits {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    Fin (prefixCapacity r k reg w n+1+a) → Bool :=
  fun i => (payload pub H limit burst start j e n advice free)[i.val]'(by rw [payload_length]; exact i.isLt)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteWiring
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA.Pins

variable {p reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]

/-- The public values and reserved literal bits of one physical installation. -/
structure SiteData (R r reg k w a : ℕ) where
  /-- Team-local public ISA operand bank. -/
  publicWords : Fin (R+1) → Fin k → Word w
  /-- Logical block tick cap H, supplied to the RAM meter independently of the sorting bucket. -/
  block : Word w
  /-- Public elapsed-tick cap. -/
  limit : Word w
  /-- Public burst-size cap. -/
  burst : Word w
  /-- The prescribed initial registers on each team's first processor. -/
  registers : Fin (R+1) → Fin reg → Word w
  /-- One distributed advice bit in the common literal position of each processor. -/
  advice : Fin (R+1) → Fin r → Bool
  /-- Remaining free literal bits, e.g. the local site descriptions. -/
  free : Fin (R+1) → Fin r → Fin a → Bool

variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- Public initial frame, including the actual entry PC and zero elapsed ticks. -/
def SiteData.start (u : Fin (R+1)) : Frame w reg :=
  initial (TeamTapeInputEmit.word w P.base.entry.val) (S.registers u)

/-- All free bits following the four compact input/record fields in one physical literal. -/
def SiteData.siteBits (n e : ℕ) (u : Fin (R+1)) (j : Fin r) :
    Fin (prefixCapacity r k reg w n+1+a) → Bool :=
  payloadBits (S.publicWords u) S.block S.limit S.burst (S.start P u)
    j e n (S.advice u j) (S.free u j)

/-- Bit budget for a physical interpreter prefix, including its actual serialized table. -/
def fitsWith (physical : UniversalMachine.Program) (reg k r w a R link n e : ℕ) : Prop :=
  entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link +
    Wires.innerWidth r reg w e (w+1) ≤ n

/-- Physical slots for an arbitrary fixed interpreter table and the stated RAM template.
The complete prefix of that very interpreter is part of the initialized memory. -/
noncomputable def wiringWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program p reg k routines)
    (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) :
    Wiring R r (cutWidth n+(setupWidth (w+1) n+(prefixCapacity r k reg w n+1+a))) d link
      (Wires.innerWidth r reg w e (w+1)) n (Wires.Edge r reg w e (w+1)) :=
  entryWiring physical (S.siteBits P n e) Wires.ownerSlots d link n (w+1) (2^e) fit

/-- The actual site table's program prefix and its three memory fields, together with
all owner handoff and sorting slots, fit in the common processor length. -/
def Fits (r w a R link n e : ℕ) : Prop :=
  entryStride (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link +
    Wires.innerWidth r reg w e (w+1) ≤ n

/-- The contraction uses the concrete fixed processor program, the actual fixed-width owner
wiring, and all finite input and record parameters pinned in the literal itself. -/
noncomputable def wiring (d link n e : ℕ) (fit : Fits P lib r w a R link n e) :
    Wiring R r (cutWidth n+(setupWidth (w+1) n+(prefixCapacity r k reg w n+1+a))) d link
      (Wires.innerWidth r reg w e (w+1)) n (Wires.Edge r reg w e (w+1)) :=
  entryWiring (TeamSite.Processor.machine P lib) (S.siteBits P n e) Wires.ownerSlots d link n
    (w+1) (2^e) fit

/-- The interior stream presented by a real signed input consists of the two existing
register handoffs, the assigned virtual sorter streams and their fixed zero padding. -/
def ownerStream {e : ℕ} (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  Wires.frameInput (Wires.edgeEquiv int).1 true j ++ Wires.frameInput (Wires.edgeEquiv int).1 false j ++
    TeamTapeInputRoute.ownerBits (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) ++
    List.replicate (Wires.innerWidth r reg w e (w+1) -
      (Wires.activeSlots j : List (Option (Wires.Edge r reg w e (w+1)))).length) false

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteAdvice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA RoutingISA.Pins

variable {p reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- Absolute literal offset of the distributed advice bit on every processor, after its
program prefix, four compact startup parameters, and padded control metadata. -/
noncomputable def adviceOffset (r w n : ℕ) : ℕ :=
  (programPrefix (TeamSite.Processor.machine P lib)).length + cutWidth n + setupWidth (w+1) n +
    prefixCapacity r k reg w n

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end


