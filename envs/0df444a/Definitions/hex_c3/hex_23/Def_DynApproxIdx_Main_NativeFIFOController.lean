-- Prove2me | Definitions.hex_c3.hex_23.Def_DynApproxIdx_Main_NativeFIFOController
-- name    : DynApproxIdx_Main_NativeFIFOController
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:03:04.585899+00:00
-- url     : https://prove2.me/theorems/c3234ea8-6852-540a-a4ad-e87f481f6b7b
-- title:
--   Finite linked FIFO supervisor for two-phase replay
-- statement:
--   A real finite direct banked word-RAM program includes chronological streaming live operations, bounded startup of new background instances, a full balanced frozen-text worker, deferred FIFO jobs, measured per-round retirement, and three rotating source banks. Static region headers and one-hot source program counter marks support arbitrary widths.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Native realization of two-phase replay.

import Definitions.hex_c4.hex_03.Def_DynApproxIdx_Main_FrozenSnapshotRAM
import Definitions.hex_72.hex_50.Def_DynApproxIdx_Main_BankPhaseClock
import Definitions.hex_fc.hex_b5.Def_DynApproxIdx_Main_BankRetirementLoop
import Definitions.hex_e0.hex_dc.Def_DynBrooks_StreamingSourceJob
import Definitions.hex_f4.hex_59.Def_DynBrooks_QueueBankKernel
import Definitions.hex_e2.hex_ad.Def_DynBrooks_RelocateBankRegisters

namespace DynApproxIdx.Main
namespace NativeFIFO
open DynBrooks

/-- All labels are static. Only the identity of one of three source banks is
selected at run time, so no unbounded phase or operation number occupies a word. -/
inductive Label where
  | start | waitInput | edit | editIns | editDel | pushEdit | query | runLive | liveDone
  | bootNext | bootIns | bootDel | bootFinished | round | noService | workSlice
  | workTick | workDone | initSlice | initTick | initTry | initSave | initDone
  | serve | fromSnapshot | snapshotIns | snapshotZero | snapshotLetter | snapshotDel
  | fromQueue | queueIns | queueDel | issue | sweep | clock | rotate | launch
  | logs | logsFinish | quota | quotaFinish | markBackground | measure | trap
  | liveImage (bank : Fin 3) | initImage (bank : Fin 3) | jobImage (bank : Fin 3)
  | sweepImage (bank : Fin 3) | resetImage (bank : Fin 3) | measureImage (bank : Fin 3)
  | workerImage
  deriving DecidableEq, Repr

def labels : List Label :=
  [.start,.waitInput,.edit,.editIns,.editDel,.pushEdit,.query,.runLive,.liveDone,.bootNext,.bootIns,.bootDel,
   .bootFinished,.round,.noService,.workSlice,.workTick,.workDone,.initSlice,.initTick,.initTry,.initSave,
   .initDone,.serve,.fromSnapshot,.snapshotIns,.snapshotZero,.snapshotLetter,.snapshotDel,.fromQueue,.queueIns,.queueDel,
   .issue,.sweep,.clock,.rotate,.launch,.logs,.logsFinish,.quota,.quotaFinish,.markBackground,.measure,.trap] ++
  (List.finRange 3).map Label.liveImage ++ (List.finRange 3).map Label.initImage ++ (List.finRange 3).map Label.jobImage ++
  (List.finRange 3).map Label.sweepImage ++ (List.finRange 3).map Label.resetImage ++ (List.finRange 3).map Label.measureImage ++ [.workerImage]

/-- Pad an already encoded edit array before its balanced reduction, with a
one-record identity consisting of the current text's length. Unused leaf words
in the freshly recycled log are already zero. -/
def seededSnapshot : Program :=
  [.one 1,.sub 0 1 1,.add 2 1 1,.sub 10 28 1,.bltz 10 13,.add 28 10 0,
   .store 27 1,.add 27 27 1,.store 27 2,.add 27 27 1,.store 27 29,
   .add 27 27 30,.jmp 3] ++ frozenSnapshotRAM 13 280 ++ [.read 0]

namespace Reg
-- The source job images use 0..21. Clock, retirement and FIFO macros have
-- disjoint register files; every source PC mark is above the supervisor's file.
abbrev one := 4
abbrev zero := 5
abbrev tag := 16
abbrev position := 17
abbrev letter := 18
abbrev rawLeft := 20
abbrev headerLeft := 21
abbrev tmp := 24
abbrev ptr := 25
abbrev scratch := 27
abbrev clockBase := 32
abbrev age := 32
abbrev rounds := 33
abbrev minimum := 34
abbrev newLength := 35
abbrev live := 41
abbrev background := 42
abbrev retired := 43
abbrev scale := 47
abbrev retireBase := 48
abbrev queueBase := 64
abbrev head := 64
abbrev tail := 65
abbrev k := 80
abbrev booting := 81
abbrev bootCursor := 82
abbrev cap := 83
abbrev two := 84
abbrev three := 85
abbrev five := 86
abbrev seven := 87
abbrev eight := 88
abbrev regionStride := 89
abbrev oldText := 90
abbrev nextText := 91
abbrev frozenLog := 92
abbrev openLog := 93
abbrev treeScratch := 94
abbrev frozenCount := 95
abbrev openCount := 96
abbrev baseLength := 97
abbrev snapCursor := 98
abbrev snapLimit := 99
abbrev workQuota := 100
abbrev initQuota := 101
abbrev workReady := 102
abbrev initReady := 103
abbrev bgTag := 104
abbrev bgPos := 105
abbrev bgLetter := 106
abbrev bgPending := 107
abbrev remaining := 108
abbrev service := 109
abbrev sweepQuota := 110
abbrev m := 111
abbrev logNow := 112
abbrev logPower := 113
abbrev workFactor := 114
abbrev wordMinusOne := 115
end Reg

abbrev snapshotBank := 3
abbrev queueBank := 4

def sourceMarks (R : Program) (bank : Fin 3) := 128+bank.val*R.length
def workerMarks (R : Program) := 128+3*R.length

def copy (dst src : ℕ) : BankInstr := .core (.add dst src Reg.zero)
def clear (dst : ℕ) : BankInstr := copy dst Reg.zero
def inc (dst : ℕ) : BankInstr := .core (.add dst dst Reg.one)
def dec (dst : ℕ) : BankInstr := .core (.sub dst dst Reg.one)
def jump (pc : ℕ) : BankInstr := .core (.jmp pc)
def neg (reg target : ℕ) : BankInstr := .core (.bltz reg target)

/-- Compile constants from their binary digits; the instruction count depends
only on the fixed parameters of the compiled program. -/
def loadNat (dst value : ℕ) : BankProgram :=
  clear dst :: (Nat.digits 2 value).reverse.flatMap fun bit =>
    [.core (.add dst dst dst)] ++ (if bit=0 then [] else [inc dst])

def choose (reg : ℕ) (loc : Label→ℕ) (image : Fin 3→Label) : BankProgram :=
  [.core (.sub Reg.tmp reg Reg.one),neg Reg.tmp (loc (image 0)),dec Reg.tmp,
   neg Reg.tmp (loc (image 1)),jump (loc (image 2))]

def mark (base count : ℕ) : BankProgram :=
  (List.range count).map fun i=>if i=0 then .core (.sub (base+i) Reg.zero Reg.one) else clear (base+i)

def swapRegs (a b : ℕ) : BankProgram := [copy Reg.scratch a,copy a b,copy b Reg.scratch]

def virtualWord (reg src : ℕ) : BankInstr := .put snapshotBank (.lit reg) src
def writeNext (src : ℕ) : BankProgram := [.put snapshotBank (.reg Reg.ptr) src,inc Reg.ptr]

def leafPrefix : BankProgram :=
  [.core (.mul Reg.ptr Reg.openCount Reg.seven),.core (.add Reg.ptr Reg.ptr Reg.openLog)] ++
  writeNext Reg.three ++ writeNext Reg.two ++ writeNext Reg.position

def pushQueue : BankProgram :=
  [copy (Reg.queueBase+4) Reg.tag,copy (Reg.queueBase+5) Reg.position,copy (Reg.queueBase+6) Reg.letter] ++
  (queuePush queueBank).map (BankInstr.offsetRegs Reg.queueBase)

def popQueue : BankProgram :=
  (queuePop queueBank).map (BankInstr.offsetRegs Reg.queueBase) ++
  [copy Reg.tag (Reg.queueBase+4),copy Reg.position (Reg.queueBase+5),copy Reg.letter (Reg.queueBase+6)]

def bgToJob : BankProgram :=
  [copy Reg.tag Reg.bgTag,copy Reg.position Reg.bgPos,copy Reg.letter Reg.bgLetter,
   copy Reg.headerLeft Reg.bgPending,clear Reg.rawLeft]

def jobToBg : BankProgram :=
  [copy Reg.bgTag Reg.tag,copy Reg.bgPos Reg.position,copy Reg.bgLetter Reg.letter,copy Reg.bgPending Reg.headerLeft]

def sourceLayout (R : Program) (b : Fin 3) (entry resume blocked stuck : ℕ) (expose : Bool) : JobLayout :=
  ⟨entry,sourceMarks R b,b.val,resume,resume,blocked,stuck,expose⟩

/-- The body of a labelled scheduler block. All indirect accesses name a
sparse bank. Branch destinations and source register marks are static. -/
def block (R : Program) (cap initSteps : ℕ) (loc : Label→ℕ) (label : Label) : BankProgram :=
  let enter:=loc label
  let go:=fun (l : Label)=>jump (loc l)
  match label with
  | .start =>
    [.core (.one Reg.one),.core (.sub Reg.zero Reg.one Reg.one),.core (.read Reg.k)] ++
    loadNat Reg.two 2 ++ loadNat Reg.three 3 ++ loadNat Reg.five 5 ++
    loadNat Reg.seven 7 ++ loadNat Reg.eight 8 ++ loadNat Reg.cap cap ++
    loadNat Reg.initQuota initSteps ++ loadNat Reg.workFactor 131072 ++
    [.core (.shl Reg.minimum Reg.one Reg.k),copy Reg.scale Reg.minimum,
     .core (.add Reg.rounds Reg.scale Reg.seven),.core (.udiv Reg.rounds Reg.rounds Reg.eight),
     copy (Reg.clockBase+4) Reg.one,copy (Reg.clockBase+5) Reg.zero,
     copy (Reg.clockBase+6) Reg.cap,copy (Reg.clockBase+13) Reg.seven,copy (Reg.clockBase+14) Reg.eight,
     clear Reg.live,copy Reg.background Reg.one,copy Reg.retired Reg.two,
     copy (Reg.queueBase+2) Reg.one,copy (Reg.queueBase+3) Reg.zero,
     copy (Reg.retireBase+3) Reg.zero,copy (Reg.retireBase+4) Reg.one,
     .core (.sub Reg.wordMinusOne Reg.zero Reg.one),.core (.shr Reg.regionStride Reg.wordMinusOne Reg.five),
     inc Reg.regionStride,copy Reg.oldText Reg.regionStride,
     .core (.add Reg.nextText Reg.oldText Reg.regionStride),.core (.add Reg.frozenLog Reg.nextText Reg.regionStride),
     .core (.add Reg.openLog Reg.frozenLog Reg.regionStride),.core (.add Reg.treeScratch Reg.openLog Reg.regionStride),
     copy Reg.booting Reg.one,copy Reg.tag Reg.k,copy Reg.position Reg.minimum,copy Reg.headerLeft Reg.two,
     clear Reg.rawLeft] ++ mark (sourceMarks R 0) R.length ++ [go .runLive]
  | .waitInput => replayIngress enter (loc .edit) (loc .query)
  | .edit =>
    [.core (.sub Reg.tmp Reg.tag Reg.one),neg Reg.tmp (loc .editIns),go .editDel]
  | .editIns =>
    leafPrefix ++ writeNext Reg.three ++ writeNext Reg.letter ++ writeNext Reg.two ++
    [.core (.sub Reg.tmp 3 Reg.one),.core (.sub Reg.tmp Reg.tmp Reg.position),
     .put snapshotBank (.reg Reg.ptr) Reg.tmp,copy Reg.headerLeft Reg.three,go .pushEdit]
  | .editDel =>
    leafPrefix ++ writeNext Reg.one ++ writeNext Reg.one ++ writeNext Reg.two ++
    [.core (.sub Reg.tmp 3 Reg.position),.put snapshotBank (.reg Reg.ptr) Reg.tmp,
     copy Reg.headerLeft Reg.two,go .pushEdit]
  | .pushEdit => pushQueue ++ [inc Reg.openCount,clear Reg.rawLeft,go .runLive]
  | .query => [copy Reg.rawLeft Reg.position,copy Reg.headerLeft Reg.two,go .runLive]
  | .runLive => choose Reg.live loc Label.liveImage
  | .liveDone =>
    [.core (.sub Reg.tmp Reg.booting Reg.one),neg Reg.tmp (loc .round),go .bootNext]
  | .bootNext =>
    [.core (.sub Reg.tmp Reg.bootCursor Reg.minimum),neg Reg.tmp (loc .bootIns),
     .core (.sub Reg.tmp Reg.tmp Reg.minimum),neg Reg.tmp (loc .bootDel),go .bootFinished]
  | .bootIns =>
    [clear Reg.tag,copy Reg.position Reg.bootCursor,clear Reg.letter,copy Reg.headerLeft Reg.three,
     clear Reg.rawLeft,inc Reg.bootCursor,go .runLive]
  | .bootDel =>
    [copy Reg.tag Reg.one,clear Reg.position,copy Reg.headerLeft Reg.two,clear Reg.rawLeft,
     inc Reg.bootCursor,go .runLive]
  | .bootFinished => [clear Reg.booting,go .launch]
  | .round =>
    [copy Reg.newLength 3,.core (.add Reg.tmp Reg.age Reg.one),.core (.add Reg.tmp Reg.tmp Reg.tmp),
     .core (.sub Reg.tmp Reg.tmp Reg.rounds),neg Reg.tmp (loc .noService),
     copy Reg.service Reg.cap,go .workSlice]
  | .noService => [clear Reg.service,go .workSlice]
  | .workSlice =>
    [.core (.sub Reg.tmp Reg.workReady Reg.one),neg Reg.tmp (enter+3),go .initSlice,
     copy Reg.remaining Reg.workQuota,go .workTick]
  | .workTick =>
    [.core (.sub Reg.tmp Reg.remaining Reg.one),neg Reg.tmp (enter+4),
     copy Reg.remaining Reg.tmp,go .workerImage,.core (.sub Reg.tmp Reg.service Reg.one),
     neg Reg.tmp (loc .initSlice),go .workerImage]
  | .workDone => [copy Reg.workReady Reg.one,go .initSlice]
  | .initSlice =>
    [.core (.sub Reg.tmp Reg.initReady Reg.one),neg Reg.tmp (enter+3),go .serve] ++ bgToJob ++
    [copy Reg.remaining Reg.initQuota,go .initTick]
  | .initTick =>
    [.core (.sub Reg.tmp Reg.remaining Reg.one),neg Reg.tmp (enter+4),
     copy Reg.remaining Reg.tmp,go .initTry,.core (.sub Reg.tmp Reg.service Reg.one),
     neg Reg.tmp (loc .initSave),go .initTry]
  | .initTry => choose Reg.background loc Label.initImage
  | .initSave => jobToBg ++ [go .sweep]
  | .initDone => [copy Reg.initReady Reg.one,go .serve]
  | .serve =>
    [.core (.sub Reg.tmp Reg.service Reg.one),neg Reg.tmp (loc .sweep),
     .core (.sub Reg.tmp Reg.snapCursor Reg.snapLimit),neg Reg.tmp (loc .fromSnapshot),
     .core (.sub Reg.tmp Reg.head Reg.tail),neg Reg.tmp (loc .fromQueue),go .sweep]
  | .fromSnapshot =>
    [.core (.sub Reg.tmp Reg.snapCursor Reg.scale),neg Reg.tmp (loc .snapshotIns),go .snapshotDel]
  | .snapshotIns =>
    [clear Reg.tag,copy Reg.position Reg.snapCursor,copy Reg.headerLeft Reg.three,
     .core (.sub Reg.tmp Reg.snapCursor Reg.baseLength),neg Reg.tmp (loc .snapshotLetter),go .snapshotZero]
  | .snapshotZero => [clear Reg.letter,inc Reg.snapCursor,go .issue]
  | .snapshotLetter =>
    [.core (.add Reg.ptr Reg.snapCursor Reg.snapCursor),.core (.add Reg.ptr Reg.ptr Reg.two),
     .core (.add Reg.ptr Reg.ptr Reg.nextText),.fetch snapshotBank (.reg Reg.ptr) Reg.letter,
     inc Reg.snapCursor,go .issue]
  | .snapshotDel =>
    [copy Reg.tag Reg.one,copy Reg.position Reg.baseLength,copy Reg.headerLeft Reg.two,inc Reg.snapCursor,go .issue]
  | .fromQueue => popQueue ++
    [.core (.sub Reg.tmp Reg.tag Reg.one),neg Reg.tmp (loc .queueIns),go .queueDel]
  | .queueIns => [copy Reg.headerLeft Reg.three,go .issue]
  | .queueDel => [copy Reg.headerLeft Reg.two,go .issue]
  | .issue => [clear Reg.rawLeft,dec Reg.service] ++ choose Reg.background loc Label.jobImage
  | .sweep => [copy (Reg.retireBase+2) Reg.sweepQuota] ++ choose Reg.retired loc Label.sweepImage
  | .sweepImage b =>
    (retirementBankCode b.val enter).map (BankInstr.offsetRegs Reg.retireBase) ++ [go .clock]
  | .clock =>
    (phaseClockCode enter (loc .waitInput) (loc .rotate)).map (BankInstr.offsetRegs Reg.clockBase)
  | .rotate =>
    swapRegs Reg.oldText Reg.nextText ++ swapRegs Reg.frozenLog Reg.openLog ++
    [copy Reg.frozenCount Reg.openCount,clear Reg.openCount,go .launch]
  | .launch =>
    [copy Reg.baseLength 3,clear Reg.snapCursor,.core (.add Reg.snapLimit Reg.scale Reg.scale),
     .core (.sub Reg.snapLimit Reg.snapLimit Reg.baseLength),clear Reg.head,clear Reg.tail,
     clear Reg.workReady,clear Reg.initReady,clear Reg.rawLeft,copy Reg.bgTag Reg.k,
     copy Reg.bgPos Reg.scale,clear Reg.bgLetter,copy Reg.bgPending Reg.two,copy Reg.m Reg.one,go .logs]
  | .logs =>
    [.core (.sub Reg.tmp Reg.m Reg.frozenCount),neg Reg.tmp (enter+3),go .logsFinish,
     .core (.add Reg.m Reg.m Reg.m),go .logs]
  | .logsFinish =>
    [virtualWord 20 Reg.seven,.core (.mul Reg.tmp Reg.m Reg.seven),virtualWord 21 Reg.tmp,
     virtualWord 22 Reg.frozenLog,virtualWord 23 Reg.treeScratch,virtualWord 25 Reg.oldText,
     virtualWord 26 Reg.nextText,.core (.mul Reg.ptr Reg.frozenCount Reg.seven),
     .core (.add Reg.ptr Reg.ptr Reg.frozenLog),virtualWord 27 Reg.ptr,.core (.sub Reg.tmp Reg.m Reg.frozenCount),
     virtualWord 28 Reg.tmp,virtualWord 29 Reg.baseLength,virtualWord 30 Reg.five,
     clear Reg.logNow,copy Reg.logPower Reg.one,go .quota]
  | .quota =>
    [.core (.sub Reg.tmp Reg.logPower Reg.scale),neg Reg.tmp (enter+3),go .quotaFinish,
     .core (.add Reg.logPower Reg.logPower Reg.logPower),inc Reg.logNow,go .quota]
  | .quotaFinish =>
    [.core (.add Reg.tmp Reg.logNow Reg.one),.core (.mul Reg.workQuota Reg.tmp Reg.workFactor)] ++
    mark (workerMarks R) seededSnapshot.length ++ [go .markBackground]
  | .markBackground => choose Reg.background loc Label.resetImage
  | .resetImage b => mark (sourceMarks R b) R.length ++ [go .measure]
  | .measure => choose Reg.retired loc Label.measureImage
  | .measureImage b =>
    [.count b.val Reg.tmp,.core (.udiv Reg.sweepQuota Reg.tmp Reg.rounds),inc Reg.sweepQuota,go .waitInput]
  | .trap => [go .trap]
  | .liveImage b =>
    (sourceLayout R b enter enter (loc .liveDone) (loc .trap) true).code R
  | .initImage b =>
    (sourceLayout R b enter (loc .initTick) (loc .initDone) (loc .trap) false).code R
  | .jobImage b =>
    (sourceLayout R b enter enter (loc .serve) (loc .trap) false).code R
  | .workerImage =>
    let coroutine : CoroutineLayout := ⟨enter,workerMarks R,snapshotBank,loc .workTick,loc .trap,loc .workDone,
      loc .trap,false,false⟩
    coroutine.code seededSnapshot

/-- Prefix lengths are independent of branch targets. The machine is a single
finite list assembled before its width, input, and tapes are given. -/
def labelOffsets : List (Label × ℕ) → ℕ → List (Label × ℕ)
  | [],_ => []
  | (label,size)::rest,entry => (label,entry)::labelOffsets rest (entry+size)

def offsets (R : Program) (cap initSteps : ℕ) : List (Label × ℕ) :=
  labelOffsets (labels.map fun l=>(l,(block R cap initSteps (fun _=>0) l).length)) 0

def lookup (table : List (Label × ℕ)) (l : Label) : ℕ := (table.lookup l).getD 0

def address (R : Program) (cap initSteps : ℕ) := lookup (offsets R cap initSteps)

def program (R : Program) (cap initSteps : ℕ) : BankProgram :=
  let loc:=lookup (offsets R cap initSteps)
  labels.flatMap (block R cap initSteps loc)

end NativeFIFO
end DynApproxIdx.Main

namespace DynApproxIdx.Main.NativeFIFO
open DynBrooks

/-- Each named block appears at its computed static address; all core indirect
accesses are confined to the source instruction encoded inside its bank. -/
def LinkedProgramSpec : Prop := ∀ (R : Program) (cap initSteps : ℕ),
  let L:=program R cap initSteps; let loc:=address R cap initSteps;
  L.direct ∧ ∀ l i, i<(block R cap initSteps loc l).length → L[loc l+i]?=(block R cap initSteps loc l)[i]?
end DynApproxIdx.Main.NativeFIFO


