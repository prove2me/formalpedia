-- Prove2me | Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T09:19:59.125488+00:00
-- url     : https://prove2.me/theorems/5b4145ae-0ca3-55d6-947e-4eef2efaf8fb
-- title:
--   The initialized Bernstein scheduler with its first-report normalization and restore
-- statement:
--   Install the first-report gates that preserve the original report, emit just the live initial pieces, and restore the decomposer's saved report before its next activation.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_3f.hex_2c.Def_AdaptiveRefresh_Main_Reduction_SchedulerLinkedProgram

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private def initialFilterSetup : List ArithmeticInstruction :=
  [.natConst 8 0, .natAdd 0 56 13, .natAdd 48 1 8, .natAdd 1 46 8]

private def initialFilterLookup : List ArithmeticInstruction :=
  initialFilterSetup ++ (contextMemoryCode false false).map (relocateBranch initialFilterSetup.length)

private def initialFilterWrite : List ArithmeticInstruction :=
  [.natAdd 1 48 8, .natBranch 7 8 2 9,
    .natStore 30 13, .natAdd 30 30 12, .natStore 30 14, .natAdd 30 30 12,
    .natStore 30 15, .natAdd 30 30 12, .natAdd 47 47 9]

def schedulerInitialFilterRow : List ArithmeticInstruction :=
  initialFilterLookup ++ initialFilterWrite.map (relocateBranch initialFilterLookup.length)

def schedulerInitialCopyFields : List ArithmeticInstruction :=
  [.natConst 8 0, .natConst 9 1, .natBranch 30 8 9 3,
    .natLoad 13 28, .natStore 25 13, .natAdd 28 28 12, .natAdd 25 25 12,
    .natSub 30 30 9, .jump 2]

private def initialReportAddresses : List ArithmeticInstruction :=
  [.natConst 0 1] ++ contextAddressCode.map (relocateBranch 1) ++
  [.natConst 8 0, .natConst 9 1, .natConst 13 3,
    .natSub 52 4 13, .natSub 53 52 9, .natSub 54 28 12,
    .natAdd 51 54 52]

private def initialBackupSetup : List ArithmeticInstruction :=
  [.natAdd 28 54 8, .natAdd 25 51 8, .natAdd 55 60 8, .natAdd 30 55 55,
    .natAdd 30 30 55, .natAdd 30 30 9]

private def initialBackup : List ArithmeticInstruction :=
  let front := initialReportAddresses ++ initialBackupSetup
  front ++ schedulerInitialCopyFields.map (relocateBranch front.length) ++ [.natAdd 28 54 12]

private def initialDirectory (store : Bool) : List ArithmeticInstruction :=
  [.natConst 8 0, .natAdd 48 1 8, .natAdd 1 52 8, .natAdd 0 56 27] ++
    (contextMemoryCode false store).map (relocateBranch 4) ++ [.natAdd 1 48 8]

private def initialDirectoryValue (create : Bool) : List ArithmeticInstruction :=
  if create then [.natConst 8 0,.natAdd 7 53 8] else [.natConst 7 0]

private def initialDirectoryWrite (base : ℕ) (create : Bool) : List ArithmeticInstruction :=
  let setup := initialDirectoryValue create
  setup ++ (initialDirectory true).map (relocateBranch (base+setup.length))

private def initialRemoval (base again : ℕ) : List ArithmeticInstruction :=
  initialDirectoryWrite base false ++ [.jump again]

private def initialEraseFlag : List ArithmeticInstruction :=
  let select : List ArithmeticInstruction := [.natAdd 1 7 8,.natAdd 0 56 15,.natConst 7 1]
  select ++ (contextMemoryCode false true).map (relocateBranch select.length) ++ [.natAdd 1 48 8]

private def initialErase (base again : ℕ) : List ArithmeticInstruction :=
  let lookup := (initialDirectory false).map (relocateBranch base)
  lookup ++ initialEraseFlag.map (relocateBranch (base+lookup.length)) ++ [.jump again]

private def initialCreation (base again : ℕ) : List ArithmeticInstruction :=
  let put := initialDirectoryWrite base true
  let before := put ++ [.natSub 53 53 9]
  before ++ skipBirthPayloadCode.map (relocateBranch (base+before.length)) ++ [.jump again]

private def initialOutputSetup : List ArithmeticInstruction :=
  [.natConst 8 0,.natSub 53 52 9,.natAdd 60 55 8,.natAdd 28 51 12,
    .natAdd 30 54 12,.natConst 62 0,.natAdd 1 52 9]

private def readInitialFields : List ArithmeticInstruction :=
  [.natLoad 13 28,.natAdd 28 28 12,.natLoad 14 28,.natAdd 28 28 12,.natLoad 15 28,.natAdd 28 28 12]

private def writeInitialBirthHeader : List ArithmeticInstruction :=
  [.natConst 13 2,.natStore 30 13,.natAdd 30 30 12,.natStore 30 27,.natAdd 30 30 12,
    .natStore 30 8,.natAdd 30 30 12,.natStore 30 10,.natAdd 30 30 12,
    .natAdd 49 30 8,.natStore 30 8,.natAdd 30 30 12,.natStore 30 8,.natAdd 30 30 12,
    .natAdd 50 10 8,.natConst 47 0]

private def writeInitialLabels (base : ℕ) : List ArithmeticInstruction :=
  let prepare : List ArithmeticInstruction := [.natAdd 25 30 8,.natAdd 30 50 50,.natAdd 30 30 50]
  prepare ++ schedulerInitialCopyFields.map (relocateBranch (base+prepare.length)) ++ [.natAdd 30 25 8]

private def writeInitialEdges (base : ℕ) : List ArithmeticInstruction :=
  let row := readInitialFields ++ (schedulerInitialFilterRow.map (relocateBranch (base+1+readInitialFields.length))) ++
    [.natSub 50 50 9,.jump base]
  .natBranch 50 8 (base+1+row.length) (base+1) :: row

private def writeInitialBirthData (base : ℕ) : List ArithmeticInstruction :=
  let labels := writeInitialLabels (base+writeInitialBirthHeader.length)
  let middle := [.natAdd 50 11 8]
  let edges := writeInitialEdges (base+writeInitialBirthHeader.length+labels.length+middle.length)
  writeInitialBirthHeader ++ labels ++ middle ++ edges ++
    [.natStore 49 47,.natAdd 62 62 10,.natAdd 62 62 47,.natConst 8 2,.natAdd 62 62 8]

private def writeInitialBirth (base again : ℕ) : List ArithmeticInstruction :=
  writeInitialBirthData base ++ [.jump again]

private def initialEmitBranch (base birth skip : ℕ) : List ArithmeticInstruction :=
  [.natAdd 46 53 8,.natSub 53 53 9,
    .natBranch 46 7 (base+3) skip,.natBranch 7 46 birth skip]

private def emitInitialBirth (base again : ℕ) : List ArithmeticInstruction :=
  let lookup := (initialDirectory false).map (relocateBranch base)
  let check := base+lookup.length
  let birth := check+4
  let write := writeInitialBirth birth again
  let skip := birth+write.length
  lookup ++ initialEmitBranch check birth skip ++
    write ++ skipBirthPayloadCode.map (relocateBranch skip) ++ [.jump again]

private def initialOutputFinish (replay : ℕ) : List ArithmeticInstruction :=
  [.natStore 54 62,.natAdd 28 54 12,.natConst 8 0,.natAdd 60 62 8,.natConst 63 1,.natConst 1 1,.jump replay]

def schedulerInitialReportCode (base replay : ℕ) : List ArithmeticInstruction :=
  let backup := initialBackup.map (relocateBranch base)
  let markAt := base+backup.length
  let removeAt := markAt+(schedulerEditDispatchCode 0 0 0 0 0).length
  let remove := initialRemoval removeAt markAt
  let eraseAt := removeAt+remove.length
  let erase := initialErase eraseAt markAt
  let createAt := eraseAt+erase.length
  let create := initialCreation createAt markAt
  let setupAt := createAt+create.length
  let outputAt := setupAt+initialOutputSetup.length
  let outputBirth := outputAt+(schedulerEditDispatchCode 0 0 0 0 0).length
  let emit := emitInitialBirth outputBirth outputAt
  let finish := outputBirth+emit.length
  backup ++ schedulerEditDispatchCode markAt setupAt removeAt eraseAt createAt ++ remove ++ erase ++ create ++
    initialOutputSetup ++ schedulerEditDispatchCode outputAt finish outputAt outputAt outputBirth ++ emit ++
    initialOutputFinish replay

private def initialRestorePointers : List ArithmeticInstruction :=
  [.natConst 1 1] ++ contextFrameStartCode.map (relocateBranch 1) ++ initialReportAddresses.map
    (relocateBranch (1+contextFrameStartCode.length))

private def initialRestoreCount : List ArithmeticInstruction :=
  [.natAdd 28 51 8,.natAdd 25 54 8,.natLoad 55 51,
    .natAdd 30 55 55,.natAdd 30 30 55,.natAdd 30 30 9]

private def initialRestoreSetup : List ArithmeticInstruction :=
  initialRestorePointers++initialRestoreCount

private def initialRestoreBody : List ArithmeticInstruction :=
  initialRestoreSetup ++ schedulerInitialCopyFields.map (relocateBranch initialRestoreSetup.length) ++ [.natConst 63 2]

def schedulerInitialRestoreCode (base publish : ℕ) : List ArithmeticInstruction :=
  initialRestoreBody.map (relocateBranch base)++[.jump publish]

structure InitialReportLocations where
  rootGate : ℕ
  publishGate : ℕ
  normalize : ℕ
  restore : ℕ

private def initialReportLocations (base prepass : ℕ) : InitialReportLocations :=
  let normalize := base+4
  ⟨base,base+2,normalize,normalize+(schedulerInitialReportCode normalize prepass).length⟩

private def initialReportGates (loc : InitialReportLocations) (prepass publish : ℕ) :
    List ArithmeticInstruction :=
  [.natConst 8 0,.natBranch 63 8 loc.normalize prepass,
    .natConst 8 1,.natBranch 63 8 loc.restore publish]

def bernsteinInitializedSchedulerProgram (C K samplingK d : ℕ) (decomposer : OnlineProgram) :
    OnlineProgram :=
  let child := configurableAdditiveProgram 2000 2001
  let front := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
  let coordinator := front+schedulerBodyLength decomposer+schedulerBodyLength child
  let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets front decomposer child)
    (schedulerRegisters decomposer child) schedulerRetireHandler schedulerReconcileHandler
  let ordinary := bernsteinSchedulerProgram C K samplingK d decomposer true
  let init := initialReportLocations ordinary.length loc.prepass
  let withGate := ordinary.set (loc.dispatch-1) (.core (.jump init.rootGate))
  let withBoth := withGate.set (loc.replay+3) (.core (.natBranch 60 8 init.publishGate (loc.replay+4)))
  withBoth ++ (initialReportGates init loc.prepass loc.publish ++
    schedulerInitialReportCode init.normalize loc.prepass ++
    schedulerInitialRestoreCode init.restore loc.publish).map .core

end AdaptiveRefresh.Main.Reduction


