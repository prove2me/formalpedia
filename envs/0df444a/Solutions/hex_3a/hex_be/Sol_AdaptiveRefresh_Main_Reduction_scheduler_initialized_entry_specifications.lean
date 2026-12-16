-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initialized_entry_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T09:47:12.917224+00:00
-- url     : https://prove2.me/submissions/7c656416-7d41-4d82-95bb-775d4a8813aa

import Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
import Theorems.hex_7e.hex_ec.Thm_AdaptiveRefresh_Main_Reduction_scheduler_program_entry_specifications
import Theorems.hex_6b.hex_ab.Thm_AdaptiveRefresh_Main_Reduction_scheduler_start_layout_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialOutputFinish from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialReportLocations from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialReportGates from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialDirectoryValue from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialDirectoryWrite from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialRemoval from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialErase from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialCreation from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialOutputSetup from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private readInitialFields from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialBirthHeader from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialLabels from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialEdges from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialBirthData from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialBirth from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialEmitBranch from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private emitInitialBirth from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

private theorem initializedEntryImported_bernsteinScheduler_withArena : (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram)
    (normalize : Bool),
    ∃ continuation, unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) =
      bernsteinSchedulerProgram C K samplingK d decomposer normalize) :=
  scheduler_program_entry_specifications.2.2.2.1

private theorem initializedEntryImported_editDispatch_targets : (∀ {lower base finish remove erase birth : ℕ}
    (placed : lower ≤ base) (endTarget : lower ≤ finish) (removeTarget : lower ≤ remove)
    (eraseTarget : lower ≤ erase) (birthTarget : lower ≤ birth),
    ∀ op ∈ (schedulerEditDispatchCode base finish remove erase birth).map OnlineInstruction.core,
      SchedulerTargetsAtLeast lower op) :=
  scheduler_program_entry_specifications.2.2.2.2.2.2

private theorem initializedEntryImported_scheduler_start_layout : (∀ (C K d : ℕ) (continuation : OnlineProgram),
    unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) =
      schedulerInitializedPrefix C K d ++ continuation.map
        (relocateOnline (schedulerInitializedPrefix C K d).length)) :=
  scheduler_start_layout_specifications.1

private theorem initializedEntryImported_scheduler_start_absolute : (∀ (C K d : ℕ) (suffix : OnlineProgram)
    (targets : ∀ op ∈ suffix, SchedulerTargetsAtLeast (schedulerInitializedPrefix C K d).length op),
    let front := schedulerInitializedPrefix C K d
    let continuation := suffix.map (relativeSchedulerInstruction front.length)
    unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) = front ++ suffix) :=
  scheduler_start_layout_specifications.2.1

private theorem initializedEntryImported_schedulerBootCode_length : (∀ (base K entry : ℕ),
    (schedulerBootCode base K entry).length = 80) :=
  scheduler_start_layout_specifications.2.2.1

private theorem initialReport_placed_core {floor base : ℕ} (safe : floor ≤ base)
    (code : List ArithmeticInstruction) :
    ∀ op ∈ code.map (relocateBranch base), SchedulerTargetsAtLeast floor (.core op) := by
  intro op member
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp member
  cases raw <;> simp [relocateBranch,SchedulerTargetsAtLeast] <;> omega

private theorem initialReport_dispatch_targets {floor base finish remove erase birth : ℕ}
    (baseSafe : floor ≤ base) (finishSafe : floor ≤ finish) (removeSafe : floor ≤ remove)
    (eraseSafe : floor ≤ erase) (birthSafe : floor ≤ birth) :
    ∀ op ∈ schedulerEditDispatchCode base finish remove erase birth, SchedulerTargetsAtLeast floor (.core op) := by
  intro op member
  exact initializedEntryImported_editDispatch_targets baseSafe finishSafe removeSafe eraseSafe birthSafe _ (List.mem_map_of_mem member)



set_option maxHeartbeats 700000 in
private theorem initialReport_emit_targets {floor base again : ℕ} (placed : floor ≤ base)
    (loop : floor ≤ again) :
    ∀ op ∈ emitInitialBirth base again, SchedulerTargetsAtLeast floor (.core op) := by
  dsimp only [emitInitialBirth,initialEmitBranch,writeInitialBirth,writeInitialBirthData,writeInitialBirthHeader,
    writeInitialLabels,writeInitialEdges,readInitialFields]
  (simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true, and_true,true_and,Bool.false_eq_true,if_false,if_true]; repeat' apply And.intro)
  all_goals first
    | trivial
    | omega
    | simp only [SchedulerTargetsAtLeast] <;> omega
    | exact initialReport_placed_core (by omega) _

set_option maxHeartbeats 900000 in
private theorem initialReport_scan_targets {floor base replay : ℕ}
    (placed : floor ≤ base) (resume : floor ≤ replay) :
    ∀ op ∈ schedulerInitialReportCode base replay, SchedulerTargetsAtLeast floor (.core op) := by
  dsimp only [schedulerInitialReportCode]
  have remove (base again : ℕ) (here : floor ≤ base) (loop : floor ≤ again) :
      ∀ op ∈ initialRemoval base again, SchedulerTargetsAtLeast floor (.core op) := by
    dsimp only [initialRemoval,initialDirectoryWrite,initialDirectoryValue,Bool.false_eq_true,if_false]
    (simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true, and_true,true_and,Bool.false_eq_true,if_false,if_true]; repeat' apply And.intro)
    all_goals first
      | trivial
      | omega
      | simp only [SchedulerTargetsAtLeast] <;> omega
      | exact initialReport_placed_core (by omega) _
  have erase (base again : ℕ) (here : floor ≤ base) (loop : floor ≤ again) :
      ∀ op ∈ initialErase base again, SchedulerTargetsAtLeast floor (.core op) := by
    dsimp only [initialErase]
    (simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true, and_true,true_and,Bool.false_eq_true,if_false,if_true]; repeat' apply And.intro)
    all_goals first
      | trivial
      | omega
      | simp only [SchedulerTargetsAtLeast] <;> omega
      | exact initialReport_placed_core (by omega) _
  have create (base again : ℕ) (here : floor ≤ base) (loop : floor ≤ again) :
      ∀ op ∈ initialCreation base again, SchedulerTargetsAtLeast floor (.core op) := by
    dsimp only [initialCreation,initialDirectoryWrite,initialDirectoryValue,if_true]
    (simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true, and_true,true_and,Bool.false_eq_true,if_false,if_true]; repeat' apply And.intro)
    all_goals first
      | trivial
      | omega
      | simp only [SchedulerTargetsAtLeast] <;> omega
      | exact initialReport_placed_core (by omega) _
  unfold initialOutputSetup initialOutputFinish
  (simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true, and_true,true_and,Bool.false_eq_true,if_false,if_true]; repeat' apply And.intro)
  all_goals first
    | trivial
    | omega
    | simp only [SchedulerTargetsAtLeast] <;> omega
    | exact initialReport_placed_core (by omega) _
    | apply initialReport_dispatch_targets <;> omega
    | apply remove <;> omega
    | apply erase <;> omega
    | apply create <;> omega
    | apply initialReport_emit_targets <;> omega

private theorem initialReport_restore_targets {floor base publish : ℕ} (placed : floor ≤ base)
    (resume : floor ≤ publish) :
    ∀ op ∈ schedulerInitialRestoreCode base publish, SchedulerTargetsAtLeast floor (.core op) := by
  dsimp only [schedulerInitialRestoreCode]
  (simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true, and_true,true_and,Bool.false_eq_true,if_false,if_true]; repeat' apply And.intro)
  all_goals first | exact initialReport_placed_core (by omega) _ | trivial |
    (simp only [SchedulerTargetsAtLeast]; omega)

private theorem initializedEntryChecked_bernsteinInitializedScheduler_withArena (C K samplingK d : ℕ) (decomposer : OnlineProgram) :
    ∃ source, unweightedSchedulerProgram (denseSchedulerWithArena C K d source) =
      bernsteinInitializedSchedulerProgram C K samplingK d decomposer := by
  let start := schedulerInitializedPrefix C K d
  let child := configurableAdditiveProgram 2000 2001
  let front := start.length+(schedulerBootCode 0 samplingK 0).length
  let coord := front+schedulerBodyLength decomposer+schedulerBodyLength child
  let loc := schedulerCoordinatorLocations coord (schedulerReturnTargets front decomposer child)
    (schedulerRegisters decomposer child) schedulerRetireHandler schedulerReconcileHandler
  let ordinary := bernsteinSchedulerProgram C K samplingK d decomposer true
  let init := initialReportLocations ordinary.length loc.prepass
  let root := OnlineInstruction.core (.jump init.rootGate)
  let publish := OnlineInstruction.core (.natBranch 60 8 init.publishGate (loc.replay+4))
  let extra := (initialReportGates init loc.prepass loc.publish ++
    schedulerInitialReportCode init.normalize loc.prepass ++
    schedulerInitialRestoreCode init.restore loc.publish).map OnlineInstruction.core
  obtain ⟨continuation,layout⟩ := initializedEntryImported_bernsteinScheduler_withArena C K samplingK d decomposer true
  rw [initializedEntryImported_scheduler_start_layout] at layout
  let suffix := continuation.map (relocateOnline start.length)
  have program : ordinary = start++suffix := layout.symm
  have enough : start.length ≤ ordinary.length := by rw [program,List.length_append]; omega
  have rootSafe : start.length ≤ loc.dispatch-1 := by
    dsimp only [loc,schedulerCoordinatorLocations,coord,front]
    rw [initializedEntryImported_schedulerBootCode_length]
    omega
  have prepassSafe : start.length ≤ loc.prepass := by
    dsimp only [loc,schedulerCoordinatorLocations,coord,front]
    omega
  have replaySafe : start.length ≤ loc.replay := by
    dsimp only [loc,schedulerCoordinatorLocations,coord,front]
    omega
  have publishSafe : start.length ≤ loc.publish := by
    dsimp only [loc,schedulerCoordinatorLocations,coord,front]
    omega
  have gates : SchedulerTargetsAtLeast start.length root ∧ SchedulerTargetsAtLeast start.length publish := by
    simp only [root,publish,SchedulerTargetsAtLeast,init,initialReportLocations]
    omega
  let changed := (suffix.set (loc.dispatch-1-start.length) root).set (loc.replay+3-start.length) publish
  have safeSuffix : ∀ op ∈ changed ++ extra, SchedulerTargetsAtLeast start.length op := by
    intro op member
    rcases List.mem_append.mp member with inside|new
    · rcases List.mem_or_eq_of_mem_set inside with inside|rfl
      · rcases List.mem_or_eq_of_mem_set inside with inside|rfl
        · obtain ⟨raw,_,rfl⟩ := List.mem_map.mp inside
          cases raw with
          | core raw => cases raw <;> simp [relocateOnline,relocateBranch,SchedulerTargetsAtLeast] <;> omega
          | _ => trivial
        · exact gates.1
      · exact gates.2
    · obtain ⟨ins,hm,rfl⟩ := List.mem_map.mp new
      rcases List.mem_append.mp hm with before|restore
      · rcases List.mem_append.mp before with gate|scan
        · simp only [initialReportGates,List.mem_cons,List.not_mem_nil,or_false] at gate
          rcases gate with rfl|rfl|rfl|rfl <;> simp [SchedulerTargetsAtLeast,init,initialReportLocations] <;> omega
        · exact initialReport_scan_targets (by dsimp [init,initialReportLocations]; omega) prepassSafe ins scan
      · exact initialReport_restore_targets (by dsimp [init,initialReportLocations]; omega) publishSafe ins restore
  have installed : bernsteinInitializedSchedulerProgram C K samplingK d decomposer = start++(changed++extra) := by
    change ((ordinary.set (loc.dispatch-1) root).set (loc.replay+3) publish) ++ extra = _
    rw [program,List.set_append_right _ _ rootSafe,
      List.set_append_right _ _ (by omega : start.length ≤ loc.replay+3),List.append_assoc]
  refine ⟨(changed++extra).map (relativeSchedulerInstruction start.length),?_⟩
  rw [installed]
  exact initializedEntryImported_scheduler_start_absolute C K d _ safeSuffix

private theorem initializedEntryChecked_bernsteinInitializedScheduler_entry (C K samplingK d : ℕ) (decomposer : OnlineProgram) :
    ∃ dense, unweightedSchedulerProgram dense = bernsteinInitializedSchedulerProgram C K samplingK d decomposer := by
  obtain ⟨source,linked⟩ := initializedEntryChecked_bernsteinInitializedScheduler_withArena C K samplingK d decomposer
  exact ⟨denseSchedulerWithArena C K d source,linked⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    ∃ source, unweightedSchedulerProgram (denseSchedulerWithArena C K d source) =
      bernsteinInitializedSchedulerProgram C K samplingK d decomposer) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    ∃ dense, unweightedSchedulerProgram dense = bernsteinInitializedSchedulerProgram C K samplingK d decomposer) :=
  ⟨@initializedEntryChecked_bernsteinInitializedScheduler_withArena, @initializedEntryChecked_bernsteinInitializedScheduler_entry⟩

#print axioms solution
