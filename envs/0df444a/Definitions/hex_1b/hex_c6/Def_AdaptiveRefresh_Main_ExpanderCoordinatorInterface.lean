-- Prove2me | Definitions.hex_1b.hex_c6.Def_AdaptiveRefresh_Main_ExpanderCoordinatorInterface
-- name    : AdaptiveRefresh_Main_ExpanderCoordinatorInterface
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-12T23:49:11.996885+00:00
-- url     : https://prove2.me/theorems/1bc6caa2-538f-53df-ae50-e9b8f71462db
-- title:
--   Executable expander coordinator and its pathwise guarantee
-- statement:
--   The coordinator starts exact storage or a sampled child, forwards each accepted deletion, and restarts a sampled phase when the remaining graph has dropped below half the initial size. The pathwise specification requires certified output frames and their resource bounds on every routed tape avoiding the per-phase failure events.
-- source:
--   https://arxiv.org/pdf/2612.15095#page=7

import Definitions.hex_d0.hex_be.Def_AdaptiveRefresh_Main_ExpanderRoutedScheduler

set_option autoImplicit false

open MeasureTheory Filter VehicleRoutingSurvey.Routing
open scoped ENNReal BigOperators Topology

namespace AdaptiveRefresh.Main.Reduction

/-- Real register 1 holds the requested relative accuracy. Register 2 holds
the verified bit scale `1 + log2 (max 2 m)`. The block writes the additive
accuracy back to register 1 and reserves only registers 2 through 4. -/
def expanderAccuracyCode (D q : ℕ) : List ArithmeticInstruction :=
  [.realConst 3 (D : ℚ), .realConst 4 1, .realAdd 2 2 4] ++
    List.replicate (8 + 2 * q) (.realMul 3 3 2) ++ [.realDiv 1 1 3]

def bootAccuracyInput : List ArithmeticInstruction :=
  [.realConst 5 0, .realAdd 1 0 5, .realAdd 7 2 5]

def bootAccuracyOutput : List ArithmeticInstruction := [.realAdd 6 1 5, .realAdd 2 7 5]

/-- Compute the child's tolerance in the boot register while keeping the
original real capacity bit count for the sampling coefficient. -/
def expanderAccuracyForBootCode (D q : ℕ) : List ArithmeticInstruction :=
  bootAccuracyInput ++ (expanderAccuracyCode D q).map (relocateBranch 3) ++ bootAccuracyOutput

/-- Skip a deleted birth slot before writing the next child's input row. -/
def expanderPhaseEdgeGate (take skip : ℕ) : List ArithmeticInstruction :=
  [.realConst 6 0, .realBranch 5 6 skip take]

/-- Load one immutable edge from the sampled child's birth arrays, using
the input convention of the existing child-row append block. -/
def loadExpanderPhaseRow : List ArithmeticInstruction :=
  [.natAdd 5 107 4, .natLoad 13 5, .natAdd 5 108 4, .natLoad 14 5,
    .natAdd 5 109 4, .natLoad 15 5, .realConst 14 1]

def appendExpanderPhaseRow : List ArithmeticInstruction :=
  loadExpanderPhaseRow ++ appendChildEdgeCode.map (relocateBranch loadExpanderPhaseRow.length)

section

variable {slots : ℕ}

noncomputable def expanderBirthState (P : OnlineProgram) (n m T : ℕ) (eps : ℝ) (G : Graph)
    (S : Strategy) (tapes : Fin (slots + 1) → BucketTape) (ticks : ℕ) :
    InteractionState × (Fin (slots + 1) → ℕ) :=
  (routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots)
    (fun s x => onlineStep P n m 0 T eps G true S (fun _ => x) s) tapes)^[ticks]
      ({G := G}, fun _ => 0)

def expanderBirthHit (entry : ℕ) (slot : Fin (slots + 1))
    (p : InteractionState × (Fin (slots + 1) → ℕ)) : Prop :=
  p.1.machine.pc = entry ∧ p.1.done = false ∧ p.1.machine.halted = false ∧
    schedulerActiveSlot slots p.1 = slot ∧ p.2 slot = 0

/-- Observe the first valid initialization of a phase before it reads
its tape. Its entire input can be recovered from the virtual buffer. -/
noncomputable def expanderBirthData (P : OnlineProgram) (n m T entry : ℕ) (eps : ℝ) (G : Graph)
    (S : Strategy) (slot : Fin (slots + 1)) (tapes : Fin (slots + 1) → BucketTape) : Bool × List ℕ := by
  classical
  let run := expanderBirthState P n m T eps G S tapes
  let hit (_ : History) i := expanderBirthHit entry slot (run i)
  let seen := run (replayIndex hit ([], [], []))
  exact if expanderBirthHit entry slot seen then (true, schedulerBirthWords seen.1) else (false, [])

end

/-- Place the next child's input arrays above the old edge tables and the
incident forest. The reserved header cells precede the scan cursors. -/
def expanderScanAllocateCode : List ArithmeticInstruction :=
  [.natAdd 17 107 108, .natAdd 17 17 109, .natAdd 17 17 151, .natAdd 17 17 100,
    .natAdd 17 17 112, .natAdd 17 17 112, .natAdd 17 17 112,
    .natConst 8 0, .natAdd 18 156 8,
    .natConst 8 3, .natAdd 25 17 8, .natConst 8 1, .natAdd 26 18 8, .natConst 4 0]

/-- Read a birth slot's live bit. The source arrays and registers used by
the sampled loop are preserved. Register 4 carries the slot. -/
def sampledPhaseLiveBitCode : List ArithmeticInstruction :=
  [.natAdd 5 108 4, .natLoad 6 5, .natAdd 5 151 6, .natLoad 7 5,
    .natAdd 5 113 4, .natAdd 5 7 5, .realLoad 5 5]

def expanderScanSlotCode : List ArithmeticInstruction :=
  sampledPhaseLiveBitCode ++
    (expanderPhaseEdgeGate 2 18).map (relocateBranch 7) ++
    appendExpanderPhaseRow.map (relocateBranch 9)

def expanderScanGuard : List ArithmeticInstruction := [.natBranch 112 4 29 1]

def expanderScanAdvance : List ArithmeticInstruction :=
  [.natConst 16 1, .natAdd 4 4 16, .jump 0]

/-- Walk the birth slots in input order, from register 4 through the
exclusive length in register 112. Both paths through the slot block advance
the scan once. -/
def expanderScanLoopCode : List ArithmeticInstruction :=
  expanderScanGuard ++ expanderScanSlotCode.map (relocateBranch 1) ++ expanderScanAdvance

def expanderRestartScanCode : List ArithmeticInstruction :=
  expanderScanAllocateCode ++ expanderScanLoopCode.map (relocateBranch 14)

/-- The portion of the next child's input already written by the scan. The
three natural fields and one real weight are stored in separate arrays. -/
def ExpanderScanBuffer (nm : ℕ → ℕ) (rm : ℕ → ℝ) (a r : ℕ) (rows : Graph) : Prop :=
  ∀ i (hi : i < rows.length),
    nm (a + 3 * i) = rows[i].id ∧ nm (a + 3 * i + 1) = rows[i].u ∧
      nm (a + 3 * i + 2) = rows[i].v ∧ rm (r + i) = rows[i].weight

/-- The scan is certified on the pre-yield state. All terms are runtime
observations, so the event need not quantify over any hidden sampler
invariant. -/
def ExpanderSamplerScans (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (G : Graph) (S : Strategy) (tape : ℕ → ℝ) : Prop :=
  let r := interaction P n m 0 T eta G true S tape
  ∃ stop, (r stop).done = true ∧
    ∀ i < stop, let s := r i
      s.done = false → s.machine.halted = false → P[s.machine.pc]? = some .yield →
        s.machine.pc = 1270 ∧
        let start := {s.machine with pc := 0}
        let alloc := (arithmeticStep expanderScanAllocateCode)^[14] start
        ∃ ticks ≤ 29 * G.length + 15,
          let t := (arithmeticStep expanderRestartScanCode)^[ticks] start
          t.pc = 43 ∧ t.halted = false ∧
            t.nr 25 = alloc.nr 17 + 3 + 3 * s.G.length ∧
            t.nr 26 = alloc.nr 18 + 1 + s.G.length ∧
            ExpanderScanBuffer t.nm t.rm (alloc.nr 17 + 3) (alloc.nr 18 + 1) s.G

/-- Only an unclipped dense sampled child ever retires through the live
edge scan. The clipped and sparse branches execute exact storage. -/
def expanderBirthRestartSuccess (K m : ℕ) (confidence eta : ℝ)
    (words : List ℕ) (S : Strategy) (tape : BucketTape) : Prop :=
  let G := schedulerBirthGraph words
  let n := words.headD 0
  let strength := K * (capacityBits (max 2 m)) ^ 2
  sampledBirthSuccess K m confidence eta words S tape ∧
    (n < G.length ∧ budgetSamplingRate strength G.length eta (initialMaxDegree n G) ≠ 1 →
      ExpanderSamplerScans (sampledRefreshProgram strength) n G.length G.length eta G S tape)

/-- With the other slots' tapes fixed, this is the standalone
adversary induced on the selected slot by the physical scheduler. -/
noncomputable def expanderInducedStrategy (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) : Strategy :=
  let advance s x := onlineStep P n m 0 T ε G true S (fun _ => x) s
  replayedChildResponse (Prod.fst ⁻¹' schedulerDrawStates P) (schedulerDeliveryEvents slots resume slot)
    (fun p => schedulerActiveSlot slots p.1) (monitorScheduler slots decomposition piece advance)
    tapes ((({G := G} : InteractionState),fun _ => 0),fun _ => 0) slot (fun h => h.2.2.length)
    (fun p => p.2 slot) (fun p => schedulerEncodedMessage p.1)

def expanderPhaseRestartFailure {slots : ℕ} (P : OnlineProgram) (n m T : ℕ)
    (entry callback resume K : ℕ) (eps eta confidence : ℝ) (G : Graph) (S : Strategy)
    (slot : Fin (slots + 1)) : Set (Fin (slots + 1) → BucketTape) :=
  {tapes | let birth := expanderBirthData P n m T entry eps G S slot tapes
    birth.1 = true ∧ ValidGraph (birth.2.headD 0) (schedulerBirthGraph birth.2) ∧
      ¬ expanderBirthRestartSuccess K m confidence eta birth.2
        (expanderInducedStrategy slots callback callback resume P n m T eps G S tapes slot) (tapes slot)}

def bootCapacityInput : List ArithmeticInstruction :=
  [.natConst 0 2, .natBranch 25 0 2 4, .natConst 8 0, .jump 6,
    .natConst 8 0, .natAdd 0 25 8]

/-- Set the physical stride exponent from the outer capacity and retain
its exact real value for the sampling rate and accuracy calculations. -/
def expanderCapacityForBootCode : List ArithmeticInstruction :=
  bootCapacityInput ++ capacityBitsCode.map (relocateBranch 6)

/-- The checked context address kernel already computes the needed
power-of-two product. Removing the active slot recovers the base of the
same virtual address in context zero. -/
def expanderContextZeroAddressCode (dst : ℕ) : List ArithmeticInstruction :=
  contextAddressCode ++ [.natSub dst 4 1]

/-- Use coordinator registers in the compiler's preserved control range. Registers 60 through 62 store the live count, phase birth count, and vertex count. -/
def expanderCoordinatorDispatchCode : List ArithmeticInstruction :=
  [.natConst 8 1, .natSub 60 60 8, .natAdd 9 60 60,
    .natBranch 61 9 5 4, .natBranch 60 62 6 7]

/-- Reserve one reusable input buffer above the outer output prefix.
The context banks start above both. Each restart may reuse the same input
pointers because decremental phases only get smaller. -/
def expanderDenseSpaceCode : List ArithmeticInstruction :=
  [.natAdd 57 25 25, .natAdd 57 57 25, .natConst 8 1, .natAdd 57 57 8,
    .natAdd 58 57 8, .natAdd 56 58 57, .natAdd 56 56 62, .natConst 9 6,
    .natAdd 56 56 9, .natConst 1 1, .natConst 9 2, .natAdd 37 2 9,
    .natAdd 36 61 61, .natAdd 36 36 61, .natAdd 36 36 36, .natAdd 36 36 8]

def denseParameterPrefix (D q : ℕ) : List ArithmeticInstruction :=
  expanderCapacityForBootCode ++ (expanderAccuracyForBootCode D q).map (relocateBranch 16)

/-- The dense coordinator's input-free prologue sets its stride,
precision and reusable buffers before the existing boot loads the graph. -/
def expanderDensePrologueCode (D q : ℕ) : List ArithmeticInstruction :=
  let leading := denseParameterPrefix D q
  leading ++ expanderDenseSpaceCode.map (relocateBranch leading.length)

/-- Link the expander parameters to the scheduler's existing input load.
The continuation is the first activation of the phased additive child. -/
def expanderDenseBootstrap (pre post : OnlineProgram) (D q samplingK entry : ℕ) : OnlineProgram :=
  let start := embedCoreBlock pre (expanderDensePrologueCode D q) []
  start ++ schedulerBootCode start.length samplingK entry ++ post

/-- Choose the initial branch using the number of live input edges.
Keep the immutable vertex count and the two phase counters in the
compiler's preserved control registers. -/
def expanderInitialDispatch (exactEntry denseEntry : ℕ) : OnlineProgram :=
  [.core (.natConst 8 0), .inputNat 62 8, .core (.natConst 8 1), .inputNat 25 8,
    .core (.natConst 8 2), .inputNat 60 8, .core (.natConst 8 0),
    .inputReal 0 8, .core (.natAdd 61 60 8), .core (.natBranch 60 62 exactEntry denseEntry)]

/-- Clear just the output prefix used by the new phase. Register 11
holds the exclusive limit; the virtual inputs and context banks start
above that limit. -/
def expanderClearOutputCode : List ArithmeticInstruction :=
  [.natConst 8 0, .natConst 9 1, .natConst 10 0, .realConst 10 0,
    .natBranch 11 8 9 5, .natStore 8 10, .realStore 8 10, .natAdd 8 8 9, .jump 4]

/-- Copy an output address from a child bank into the outer output buffer.
The same address can be copied in both memory banks, so the replay loop
can discard the bank bit of a store record after decoding it. -/
def expanderOutputCellCode : List ArithmeticInstruction :=
  contextAddressCode ++ [.natLoad 7 4, .realLoad 7 4, .natStore 8 7, .realStore 8 7]

def expanderRecordGate : List ArithmeticInstruction :=
  [.natLoad 31 35, .natBranch 31 36 2 39,
    .natConst 8 0, .natConst 9 1, .natAdd 32 37 8, .natConst 33 0]

def expanderRecordAddressSetup : List ArithmeticInstruction :=
  [.natConst 0 0, .natAdd 8 33 0, .natAdd 0 8 8,
    .natConst 9 1, .natAdd 0 0 9, .natAdd 0 0 56]

def expanderRecordPrefix : List ArithmeticInstruction :=
  expanderRecordGate ++ (schedulerQuotientCode false).map (relocateBranch 6) ++
    expanderRecordAddressSetup

/-- Replay one logged store that can affect the packed output. Large
addresses are skipped before the bounded quotient block. -/
def expanderOutputRecordCode : List ArithmeticInstruction :=
  expanderRecordPrefix ++ expanderOutputCellCode.map (relocateBranch 26)

def outputReplayEntry : List ArithmeticInstruction := [.natBranch 40 35 42 1]

def outputReplayBack : List ArithmeticInstruction := [.natAdd 35 35 41, .jump 0]

/-- Visit the contiguous segment of store records installed by the
compiler. Each pass copies at most one address from the active context. -/
def expanderOutputLogCode : List ArithmeticInstruction :=
  outputReplayEntry ++ expanderOutputRecordCode.map (relocateBranch 1) ++ outputReplayBack

def expanderReadDeletion : OnlineProgram := [.core (.natConst 8 1), .updateNat 15 8]

/-- Record that this child activation follows a deletion and reset the
store log without writing to either memory bank. -/
def expanderDeliveryResetCode : List ArithmeticInstruction :=
  [.natConst 63 1] ++ storeLogArenaCode.map (relocateBranch 1) ++ [.natConst 8 0, .natAdd 35 40 8]

/-- Initialization enters publication directly. A private checkpoint
after a delivered deletion must first dispatch the expired phase. -/
def expanderPhaseCallback (publish dispatch : ℕ) : OnlineProgram :=
  [.core (.natConst 8 0), .core (.natBranch 63 8 publish dispatch)]

/-- First publish one checkpoint. After the game accepts a deletion,
install that message in the child's virtual buffer and restart its store
log before visiting the saved continuation. -/
def expanderPhasePublish (base resume : ℕ) : OnlineProgram :=
  let deliver := [.yield] ++ expanderReadDeletion ++ childDeletionCode.map .core
  let reset := expanderDeliveryResetCode.map (fun op => .core (relocateBranch (base + deliver.length) op))
  deliver ++ reset ++ [.core (.jump resume)]

def prepareReplayControl : List ArithmeticInstruction :=
  [.natConst 8 5, .natAdd 0 56 8, .natConst 8 2, .natAdd 37 2 8,
    .natAdd 36 61 61, .natAdd 36 36 61, .natAdd 36 36 36, .natConst 8 1, .natAdd 36 36 8]

/-- Reconstruct the beginning of the per-activation log and the bounded
address range from the protected phase counters. -/
def expanderPrepareReplayCode : List ArithmeticInstruction :=
  prepareReplayControl ++ (expanderContextZeroAddressCode 35).map (relocateBranch 9)

/-- The deterministic restart scan ends at a child yield. The context
compiler intercepts that instruction at its private coordinator callback. -/
def expanderRestartScanChild : OnlineProgram :=
  embedCoreBlock [] expanderRestartScanCode [.yield]

def restartExportStrideStart : List ArithmeticInstruction := [.natConst 0 2]

def restartExportDestination : List ArithmeticInstruction := [.natConst 8 3, .natAdd 25 17 8]

/-- After the source address has been recovered, configure the strided
copy and direct it into the old child's original input buffer. -/
def expanderRestartExportReadyCode : List ArithmeticInstruction :=
  restartExportStrideStart ++ (expanderContextZeroAddressCode 29).map (relocateBranch 1) ++
    restartExportDestination

def restartExportPointer : List ArithmeticInstruction :=
  [.natAdd 30 60 60, .natAdd 30 30 60, .natSub 8 (childReg 25) 30,
    .natAdd 0 8 8, .natConst 9 1, .natAdd 0 0 9, .natAdd 0 0 56]

def restartExportSave : List ArithmeticInstruction := [.natConst 8 0, .natAdd 28 4 8]

/-- Recover the start of the live rows from the scan's final cursor and
translate it to the physical address expected by the strided copy. -/
def expanderRestartExportSourceCode : List ArithmeticInstruction :=
  restartExportPointer ++ contextAddressCode.map (relocateBranch 7) ++ restartExportSave

def restartCopySetup : List ArithmeticInstruction :=
  expanderRestartExportSourceCode ++ expanderRestartExportReadyCode.map (relocateBranch 18)

/-- Export the live rows from the retiring physical context into the
reusable natural input array, leaving real weights in place. -/
def expanderRestartCopyCode : List ArithmeticInstruction :=
  restartCopySetup ++ copyBirthFieldsCode.map (relocateBranch 31)

/-- Install the dimensions and accuracy around the rows from the restart
scan, and reset the child deletion-message lengths. Registers 30–32 hold
the vertex count, child capacity, and live edge count; real register 1 holds
the child's additive accuracy. -/
def expanderScanHeaderCode : List ArithmeticInstruction :=
  [.natStore 17 30, .natConst 8 1, .natAdd 9 17 8, .natStore 9 31,
    .natAdd 9 9 8, .natStore 9 32, .realStore 18 1,
    .natAdd 21 32 32, .natAdd 21 21 32, .natConst 8 3, .natAdd 21 21 8,
    .natConst 8 1, .natAdd 22 32 8, .natConst 23 0, .natConst 24 0]

def expanderNewHeader : List ArithmeticInstruction :=
  [.natConst 8 0, .natAdd 30 62 8, .natAdd 31 60 8, .natAdd 32 60 8, .realLoad 1 18]

/-- Set the replacement child's dimensions and use its old additive
tolerance. The restored context receives the shortened input arrays. -/
def expanderRestartHeaderCode : List ArithmeticInstruction :=
  expanderNewHeader ++ expanderScanHeaderCode.map (relocateBranch 5)

/-- Use the run-time sampling coefficient in the configurable child.
Keep a copy at the reserved real cell for later phases. Both the initial
and the resumed child start with a fresh store log. -/
def expanderSeedPhaseCode : List ArithmeticInstruction :=
  [.realStore 57 62, .realConst 8 0, .realAdd (childReg 2000) 62 8,
    .realAdd (childReg 2001) 63 8, .natConst 63 0, .natConst 8 0, .natAdd 35 40 8]

def expanderCoreAt (base : ℕ) (code : List ArithmeticInstruction) : OnlineProgram :=
  code.map fun op => .core (relocateBranch base op)

def expanderLocalCapacity : List ArithmeticInstruction :=
  [.natConst 8 1, .natAdd 9 17 8, .natStore 9 61]

def expanderClearLimit : List ArithmeticInstruction :=
  [.natAdd 11 60 60, .natAdd 11 11 60, .natConst 8 1, .natAdd 11 11 8]

def expanderRotatePhase : List ArithmeticInstruction :=
  [.natConst 8 1, .natAdd 1 1 8, .natConst 8 0, .natAdd 61 60 8]

def expanderRestoreCoefficient : List ArithmeticInstruction :=
  [.realLoad 62 57, .realConst 63 0]

def expanderSelectChild (exactEntry sampledEntry : ℕ) : OnlineInstruction :=
  .core (.natBranch 61 62 exactEntry sampledEntry)

def expanderResumeTargets (base : ℕ) (child : OnlineProgram) : List ℕ :=
  (List.range child.length).map (schedulerChildEntry base child)

/-- Scan has completed inside the retiring context. Copy its live rows,
reuse the input buffers, reset the visible output prefix and start a
fresh context. -/
def expanderRestartContinuation (base exactEntry sampledEntry : ℕ) (registers : List (Bool × ℕ)) :
    OnlineProgram :=
  let rows := expanderCoreAt base expanderRestartCopyCode
  let header := expanderCoreAt (base + rows.length) expanderRestartHeaderCode
  let clearSetup := rows ++ header ++ expanderClearLimit.map .core
  let clear := expanderCoreAt (base + clearSetup.length) expanderClearOutputCode
  let rotate := clearSetup ++ clear ++ expanderRotatePhase.map .core
  let restore := restoreChildRegistersCode (base + rotate.length) registers
  let initLogAt := base + rotate.length + restore.length
  let log := expanderCoreAt initLogAt storeLogArenaCode
  rotate ++ restore.map .core ++ log ++ expanderRestoreCoefficient.map .core ++
    expanderSeedPhaseCode.map .core ++ [expanderSelectChild exactEntry sampledEntry]

structure ExpanderCoordinatorAddresses where
  initialization : ℕ
  sampledChild : ℕ
  exactChild : ℕ
  restartScan : ℕ
  sampledCallback : ℕ
  dispatch : ℕ
  replay : ℕ
  publication : ℕ
  resume : ℕ
  restart : ℕ

def expanderCoordinatorAssembly (D q samplingK : ℕ) : OnlineProgram × ExpanderCoordinatorAddresses :=
  let sampled := configurableAdditiveProgram 2000 2001
  let exactChild := exactStorageOnlineProgram
  let scan := expanderRestartScanChild
  let registers := switchRegistersWithStrength (exactChild ++ scan) sampled
  let initial := expanderInitialDispatch 10 10
  let initAt := (expanderDenseBootstrap initial [] D q samplingK 0).length
  let kernelStart := expanderDenseBootstrap initial [] D q samplingK initAt
  let initLength := expanderLocalCapacity.length + expanderSeedPhaseCode.length + 1
  let sampledAt := initAt + initLength
  let exactAt := schedulerChildEntry sampledAt sampled sampled.length + 1
  let scanAt := schedulerChildEntry exactAt exactChild exactChild.length + 1
  let callbackAt := schedulerChildEntry scanAt scan scan.length + 1
  let dispatchAt := callbackAt + 4
  let replayAt := dispatchAt + expanderCoordinatorDispatchCode.length + 3
  let outputAt := replayAt + expanderPrepareReplayCode.length
  let yieldAt := outputAt + expanderOutputLogCode.length
  let resumeAt := yieldAt + (expanderPhasePublish 0 0).length
  let targets := expanderResumeTargets sampledAt sampled ++ expanderResumeTargets exactAt exactChild
  let restartAt := resumeAt + (resumeDispatchCode resumeAt targets).length
  let initialSeed := expanderLocalCapacity.map .core ++ expanderSeedPhaseCode.map .core ++
    [expanderSelectChild exactAt sampledAt]
  let sampledPrefix := kernelStart ++ initialSeed
  let exactPrefix := compiledSchedulerChild sampledPrefix callbackAt sampled []
  let scanPrefix := compiledSchedulerChild exactPrefix replayAt exactChild []
  let clippedResume := schedulerChildEntry sampledAt sampled ((exactEntryPrefix 0).length + exactStorageYieldAddress + 1)
  let callback := [.core (.natConst 8 clippedResume), .core (.natBranch 54 8 replayAt (callbackAt + 2))] ++
    expanderPhaseCallback replayAt dispatchAt
  let dispatch := expanderCoreAt dispatchAt expanderCoordinatorDispatchCode ++
    [.core (.jump replayAt), .core (.jump scanAt), .core (.jump scanAt)]
  let publish := expanderCoreAt replayAt expanderPrepareReplayCode ++
    expanderCoreAt outputAt expanderOutputLogCode ++ expanderPhasePublish yieldAt resumeAt
  let resume := (resumeDispatchCode resumeAt targets).map OnlineInstruction.core
  let restart := expanderRestartContinuation restartAt exactAt sampledAt registers
  let program := compiledSchedulerChild scanPrefix restartAt scan (callback ++ dispatch ++ publish ++ resume ++ restart)
  (program, ⟨initAt, sampledAt, exactAt, scanAt, callbackAt, dispatchAt, replayAt, yieldAt, resumeAt, restartAt⟩)

/-- The online RAM contains three private child blocks. The sampled
block has one context per birth, the exact block handles sparse graphs,
and the scan block reads a retiring context without publishing. -/
@[irreducible] def expanderCoordinatorProgram (D q samplingK : ℕ) : OnlineProgram :=
  (expanderCoordinatorAssembly D q samplingK).1

@[irreducible] def expanderCoordinatorAddresses (D q samplingK : ℕ) : ExpanderCoordinatorAddresses :=
  (expanderCoordinatorAssembly D q samplingK).2

def expanderFrameCheck (B : ResourceBounds) (n m : ℕ) (eps phi rho eta : ℝ)
    (i : ℕ) (s : InteractionState) : Prop :=
  i < s.outputs.length →
    let f := observedFrame s i
    ExpanderInputs n phi rho f.1 ∧ ExpanderPhaseFrame n phi rho eta ⟨f.1, f.2.1, f.2.2⟩ ∧
      ReweightedSubgraph n f.1 f.2.1 ∧ (f.2.1.length : ℝ) ≤ sizeBudget B n m eps ∧
      (f.2.2 : ℝ) - (observedFrame s 0).2.2 ≤ updateBudget B m i eps

/-- A certifying RAM prefix either finishes or reaches the first graph
outside the input promise. All of its published checkpoints satisfy the
additive phase certificate and the outer resource bounds. -/
def expanderTerminal (B : ResourceBounds) (n m : ℕ) (eps phi rho eta : ℝ) : Set InteractionState :=
  {s | (s.done = true ∨ ¬ExpanderInputs n phi rho s.G) ∧ 0 < s.outputs.length ∧
    ((observedFrame s 0).2.2 : ℝ) ≤ initBudget B n m eps ∧
    ∀ i, expanderFrameCheck B n m eps phi rho eta i s}

/-- The existing amplified reference accuracy, specialized to a single
birth whose horizon is its edge count. -/
noncomputable def ExpanderReferenceAnalysis (samplingK : ℕ) (confidence : ℝ) : Prop :=
  ∀ (n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy),
    0 < eps → eps < 1 / 2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
    T ≤ (n + m + 2) ^ 1 → Measurable S →
    continuousTapeLaw (budgetReferenceGood samplingK n m T eps G S (fun live H =>
      opNorm (laplacian n H - laplacian n live) ≤ eps * initialMaxDegree n G))ᶜ ≤
      ENNReal.ofReal (budgetFailureHalf m confidence)

/-- The remaining pathwise proof for the linked driver. Every clean
routed tape tuple must reach the checked terminal prefix, including
the resource bounds. -/
noncomputable def ExpanderCoordinatorPathwise : Prop :=
  ∀ (h D q samplingK : ℕ) (c K R : ℝ),
    0 < c → 1 ≤ K → 1 ≤ R → 4 * K ^ 2 * R ^ 2 ≤ (D : ℝ) → 1 ≤ samplingK →
    ∃ B : ResourceBounds, PositiveBounds B ∧
      ∀ (n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy),
        let phi := (K * logCapacity m ^ 4)⁻¹
        let rho := R * logCapacity m ^ q
        let eta := phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps
        let P := expanderCoordinatorProgram D q samplingK
        let addresses := expanderCoordinatorAddresses D q samplingK
        let slots := max 2 m
        let confidence := (c + 1) + (2 : ℝ)
        0 < eps → eps < 1 / 2 → ValidGraph n G → G.length ≤ m →
        ExpanderInputs n phi rho G → T ≤ (n + m + 2) ^ h → Measurable S →
        let advance s x := onlineStep P n m 0 T eps G true S (fun _ => x) s
        let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
          (fun s => popActivationTape (schedulerActiveSlot slots s))
        ∀ tapes, (∀ j, tapes ∉ expanderPhaseRestartFailure P n m T addresses.sampledChild addresses.publication addresses.resume samplingK
            eps eta confidence G S j) →
          ∃ ticks, ((routed^[ticks]) ({G := G}, tapes)).1 ∈ expanderTerminal B n m eps phi rho eta

end AdaptiveRefresh.Main.Reduction


