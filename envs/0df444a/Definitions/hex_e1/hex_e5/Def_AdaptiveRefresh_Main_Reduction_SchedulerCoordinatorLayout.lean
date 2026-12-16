-- Prove2me | Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T08:36:47.647478+00:00
-- url     : https://prove2.me/theorems/e1e54fad-8fe8-5a6e-94b8-98110ddced8c
-- title:
--   Executable RAM blocks and addresses of the scheduler coordinator
-- statement:
--   Assemble the birth, erase, retire, publish, and child callbacks with the frame scan and replay.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
import Definitions.hex_75.hex_d0.Def_AdaptiveRefresh_Main_Reduction_SchedulerPublicUpdate
import Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
import Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
import Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private writeUnitWeights from Definitions.hex_dd.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs

private def coreAt (start : ℕ) (code : List ArithmeticInstruction) : OnlineProgram :=
  code.map (fun op => .core (relocateBranch start op))

private def birthHeaderCode : List ArithmeticInstruction :=
  [.natConst 8 0,.natAdd 14 11 8,.realLoad 14 57] ++ allocateChildInputCode

private def birthParentSetupCode : List ArithmeticInstruction :=
  [.natConst 13 4,.natAdd 25 19 13,.natAdd 30 10 8,.natAdd 29 12 12,.natAdd 29 29 12]

private def birthEdgeSetupCode : List ArithmeticInstruction :=
  [.natConst 13 3,.natAdd 25 17 13,.natAdd 29 12 8,.natAdd 30 11 11,.natAdd 30 30 11]

private def birthParentsCode (base : ℕ) : List ArithmeticInstruction :=
  let setup := birthHeaderCode ++ birthParentSetupCode
  setup ++ copyBirthFieldsCode.map (relocateBranch (base+setup.length))

private def birthNaturalInputCode (base : ℕ) : List ArithmeticInstruction :=
  let setup := birthParentsCode base ++ birthEdgeSetupCode
  setup ++ copyBirthFieldsCode.map (relocateBranch (base+setup.length))

private def birthRealSetupCode : List ArithmeticInstruction :=
  [.natAdd 12 18 9,.realConst 13 1]

/-- Translate a create payload into the exact input consumed by the
new piece's RAM. The child's capacity is its birth edge count. -/
def schedulerBirthCode (base : ℕ) : OnlineProgram :=
  let beforeWeights := birthNaturalInputCode base ++ birthRealSetupCode
  beforeWeights.map .core ++ writeUnitWeights (base+beforeWeights.length) ++ [.core (.natAdd 12 29 8)]

private def birthAllocateSlotCode : List ArithmeticInstruction :=
  [.natConst 8 0,.natAdd 26 59 8,.natConst 9 1,.natAdd 59 59 9,.natAdd 27 27 27]

private def birthSelectSlotCode : List ArithmeticInstruction := [.natConst 8 0,.natAdd 1 26 8]

def birthDirectoryCode (base : ℕ) : List ArithmeticInstruction :=
  birthAllocateSlotCode ++ (pieceDirectoryCode true).map (relocateBranch (base+birthAllocateSlotCode.length)) ++
    birthSelectSlotCode

private def birthHeadSelectCode : List ArithmeticInstruction := [.natConst 8 0,.natAdd 45 4 8]

def birthHeadCode (base : ℕ) : List ArithmeticInstruction :=
  [.natConst 0 0] ++ ledgerRowPointerCode.map (relocateBranch (base+1)) ++
    birthHeadSelectCode ++ initializeLedgerHeadCode

def birthInstallCode (base : ℕ) : List ArithmeticInstruction :=
  let directory := birthDirectoryCode base
  directory ++ birthHeadCode (base+directory.length)

/-- Initialize the store log and enter the additive sampler. -/
def birthStartChildCode (entry : ℕ) : List ArithmeticInstruction :=
  resetStoreLogCode ++ [.natConst 37 0,.jump entry]

def birthMountCode (base childEntry : ℕ) (regs : List (Bool × ℕ)) : OnlineProgram :=
  let seed := seedRealRegisterCode 2000
  let restore := restoreChildRegistersCode (base+seed.length) regs
  (seed.map (relocateBranch base)).map .core ++ restore.map .core ++ (birthStartChildCode childEntry).map .core

/-- Allocate a piece's input buffer, register its slot, and start sampling. -/
def schedulerBirthLaunchCode (base childEntry : ℕ) (regs : List (Bool × ℕ)) : OnlineProgram :=
  let birth := schedulerBirthCode base
  let install := birthInstallCode (base+birth.length)
  let beforeSeed := birth ++ install.map .core
  beforeSeed ++ birthMountCode (base+beforeSeed.length) childEntry regs

def schedulerDecompositionCallback (base dispatch : ℕ) (regs : List (Bool × ℕ)) : OnlineProgram :=
  let park := (schedulerParkCode base regs).map .core
  park ++ coreAt (base+park.length) contextFrameStartCode ++
    [.core (.natConst 8 0),.core (.natAdd 61 12 8),.core (.jump dispatch)]

def schedulerSelectPiece (base : ℕ) : OnlineProgram :=
  [.core (.natAdd 27 27 27)] ++ coreAt (base+1) (pieceDirectoryCode false) ++
    [.core (.natConst 8 0),.core (.natAdd 1 26 8)]

def schedulerEraseCode (base resume : ℕ) (regs : List (Bool × ℕ)) : OnlineProgram :=
  let select := schedulerSelectPiece base
  let mount := (schedulerMountCode (base+select.length) regs).map .core
  let deletion := select ++ mount ++ childDeletionCode.map .core
  deletion ++ (schedulerChildHeightCode (base+deletion.length)).map .core ++ resetStoreLogCode.map .core ++
    [.core (.natAdd 37 36 8),.core (.jump resume)]

structure SchedulerEditHandler where
  words : ℕ
  code : ℕ → ℕ → OnlineProgram
  size : ∀ base dispatch, (code base dispatch).length = words

/-- Remove a piece by traversing its list of contracted output rows.
The key directory is cleared before the lifetime's slot is discarded. -/
private def retireHeadTest (loop : ℕ) : List ArithmeticInstruction :=
  let finish := loop+4+(eraseLedgerOutputCode 0).length
  [.natAdd 46 45 41,.natLoad 44 46,.natBranch 44 45 finish (loop+3)]

def schedulerRetireLoopCode (loop dispatch : ℕ) : OnlineProgram :=
  (retireHeadTest loop).map .core ++ (eraseLedgerOutputCode (loop+3)).map .core ++
    [.core (.jump loop)] ++ schedulerContinueFrameCode dispatch

def schedulerRetireCode (base dispatch : ℕ) : OnlineProgram :=
  let initial := schedulerSelectPiece base ++
    [.core (.natConst 8 0),.core (.natStore 4 8),.core (.natConst 0 0)]
  let head := coreAt (base+initial.length) ledgerRowPointerCode ++
    [.core (.natConst 8 0),.core (.natAdd 45 4 8)]
  let loop := base+initial.length+head.length
  initial ++ head ++ schedulerRetireLoopCode loop dispatch

def schedulerRetireHandler : SchedulerEditHandler :=
  ⟨131,schedulerRetireCode,fun _ _ => rfl⟩

open private relocateKernel readIndexedRow reconcileRowInit reconcileRowSelect
  reconcileRowPointer readReconcileHead from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation

private theorem coordinatorRowPointerLength : ledgerRowPointerCode.length = 27 := rfl

private theorem coordinatorEraseRowLength (base : ℕ) : (eraseLedgerOutputCode base).length = 77 := rfl

private theorem coordinatorAppendRowLength (base : ℕ) : (appendLedgerOutputCode base).length = 50 := rfl

private theorem coordinatorQuotientLength (three : Bool) : (schedulerQuotientCode three).length = 14 := by
  cases three <;> rfl

private theorem coordinatorIndexedRowLength (base next : ℕ) : (reconcileIndexedRowCode base next).length = 213 := by
  simp [reconcileIndexedRowCode, reconcileRowPointer, reconcileRowInit, reconcileRowSelect,
    relocateKernel, readIndexedRow, coordinatorRowPointerLength, coordinatorEraseRowLength,
    coordinatorAppendRowLength, contextAddressCode, readContextRowCode, projectCachedRowCode]

private theorem coordinatorReconcileLength (base dispatch : ℕ) :
    (schedulerReconcileCode base dispatch).length = 330 := by
  simp [schedulerReconcileCode, schedulerChildHeightCode, readReconcileHead, relocateKernel,
    contextAddressCode, coordinatorRowPointerLength, coordinatorQuotientLength, coordinatorIndexedRowLength]

def schedulerReconcileHandler : SchedulerEditHandler :=
  ⟨330,fun base dispatch => (schedulerReconcileCode base dispatch).map .core,
    fun base dispatch => by simpa only [List.length_map] using coordinatorReconcileLength base dispatch⟩

/-- These are the two offsets given to the child compiler at its yields. -/
def schedulerCallbacks (regs : List (Bool × ℕ)) (retire : SchedulerEditHandler) : ℕ × ℕ :=
  (0,(schedulerDecompositionCallback 0 0 regs).length +
    (schedulerEditDispatchCode 0 0 0 0 0).length + retire.words +
    (schedulerEraseCode 0 0 regs).length + (schedulerBirthLaunchCode 0 0 regs).length +
    (schedulerPublishCode 0 0 regs).length)

structure SchedulerCoordinatorLocations where
  dispatch : ℕ
  retire : ℕ
  erase : ℕ
  birth : ℕ
  publish : ℕ
  child : ℕ
  reconcile : ℕ
  resume : ℕ
  prepass : ℕ
  replay : ℕ

def schedulerCoordinatorLocations (base : ℕ) (targets : List ℕ)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler) : SchedulerCoordinatorLocations :=
  let dispatch := base+(schedulerDecompositionCallback 0 0 regs).length
  let retireAt := dispatch+(schedulerEditDispatchCode 0 0 0 0 0).length
  let eraseAt := retireAt+retire.words
  let birthAt := eraseAt+(schedulerEraseCode 0 0 regs).length
  let publishAt := birthAt+(schedulerBirthLaunchCode 0 0 regs).length
  let childAt := publishAt+(schedulerPublishCode 0 0 regs).length
  let reconcileAt := childAt+(schedulerParkCode 0 regs).length
  let resume := reconcileAt+reconcile.words
  let prepass := resume+(resumeDispatchCode resume targets).length
  let replay := prepass+(schedulerFramePrepassCode 0 0 0).length
  ⟨dispatch,retireAt,eraseAt,birthAt,publishAt,childAt,reconcileAt,resume,prepass,replay⟩

/-- The finite algorithm and handler code determines all branch locations. -/
def schedulerCoordinatorProgram (base childEntry : ℕ) (targets : List ℕ)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler) (normalize : Bool := false) : OnlineProgram :=
  let loc := schedulerCoordinatorLocations base targets regs retire reconcile
  let rootDispatch := if normalize then loc.prepass else loc.dispatch
  let childDispatch := if normalize then loc.replay else loc.dispatch
  let extra := if normalize then
    (schedulerFramePrepassCode loc.prepass loc.retire loc.replay ++
      schedulerFrameReplayCode loc.replay loc.publish loc.erase loc.birth).map .core
    else []
  schedulerDecompositionCallback base rootDispatch regs ++
    (schedulerEditDispatchCode loc.dispatch loc.publish loc.retire loc.erase loc.birth).map .core ++
    retire.code loc.retire rootDispatch ++ schedulerEraseCode loc.erase loc.resume regs ++
    schedulerBirthLaunchCode loc.birth childEntry regs ++ schedulerPublishCode loc.publish loc.resume regs ++
    (schedulerParkCode loc.child regs).map .core ++ reconcile.code loc.reconcile childDispatch ++
    (resumeDispatchCode loc.resume targets).map .core ++ extra

def SchedulerBlockAt (P : OnlineProgram) (address : ℕ) (code : OnlineProgram) : Prop :=
  ∃ pre post : OnlineProgram, pre.length = address ∧ P = pre++code++post

end AdaptiveRefresh.Main.Reduction


