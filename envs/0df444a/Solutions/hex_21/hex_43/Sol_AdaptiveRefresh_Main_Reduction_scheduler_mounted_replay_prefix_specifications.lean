-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_mounted_replay_prefix_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T17:20:53.720282+00:00
-- url     : https://prove2.me/submissions/8a57ccf9-ac22-4bb0-bbf7-e6b90a14b8ad

import Definitions.hex_f9.hex_99.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsReplayPrefix
import Theorems.hex_ef.hex_98.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_commit_specifications_part
import Theorems.hex_30.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_boundaries_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_f5.hex_59.Thm_AdaptiveRefresh_Main_Reduction_scheduler_replay_frame_batch_specifications
import Theorems.hex_ba.hex_95.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_launch_specifications
import Theorems.hex_9f.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_edit_dispatch_specifications
import Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications
import Theorems.hex_ac.hex_07.Thm_AdaptiveRefresh_Main_Reduction_child_register_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_6c.hex_ac.Thm_AdaptiveRefresh_Main_Reduction_scheduler_indexed_reconciliation_specifications
import Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_de.hex_5d.Thm_AdaptiveRefresh_Main_Reduction_resumeDispatchCode_correct
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications
import Theorems.hex_b9.hex_8c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_directory_specifications
import Theorems.hex_a9.hex_e4.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_lifetime_specifications
import Theorems.hex_ec.hex_c6.Thm_AdaptiveRefresh_Main_Reduction_scheduler_calibration_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_ae.hex_65.Thm_AdaptiveRefresh_Main_Reduction_scheduler_online_block_specifications
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private relocateKernel from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private wasRemoved from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private contractedRow from Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant

universe bundle_u1

set_option linter.defProp false in
private abbrev scheduler_initial_replay_entry_specifications := @scheduler_dense_boundaries_specifications.1

set_option linter.defProp false in
private abbrev schedulerResumeDispatch_window_slot := @scheduler_initial_replay_entry_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_delivery_monitor_specifications := @scheduler_probability_specifications.{bundle_u1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.1

set_option linter.defProp false in
private abbrev routedReadRun_tape_view := @scheduler_delivery_monitor_specifications.{bundle_u1}.1

set_option linter.defProp false in
private abbrev schedulerMonitor_yield_visit := @scheduler_delivery_monitor_specifications.{0}.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerMonitor_physical := @scheduler_delivery_monitor_specifications.{0}.2.1

set_option linter.defProp false in
private abbrev scheduler_frame_handler_specifications := @scheduler_replay_frame_batch_specifications.2.1

set_option linter.defProp false in
private abbrev scheduler_replay_header_specifications := @scheduler_replay_frame_batch_specifications.2.2.1

set_option linter.defProp false in
private abbrev scheduler_replay_edit_specifications := @scheduler_replay_frame_batch_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReplay_birthHeader_online := @scheduler_replay_header_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReplay_eraseHeader_online := @scheduler_replay_header_specifications.2.2.2.2.2

set_option linter.defProp false in
private abbrev replayDecodedHead := @scheduler_replay_header_specifications.1

set_option linter.defProp false in
private abbrev schedulerReplay_prepareBirth := @scheduler_replay_edit_specifications.2.2.1

set_option linter.defProp false in
private abbrev schedulerReplay_prepareErase := @scheduler_replay_edit_specifications.2.2.2

set_option linter.defProp false in
private abbrev SchedulerPrivateCommitFrame.directory := @scheduler_child_commit_specifications_part.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerPrivateCommitFrame.metadata := @scheduler_child_commit_specifications_part.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerSamplerCheckpoint.resume := @scheduler_sampler_lifetime_specifications.1

set_option linter.defProp false in
private abbrev schedulerRouted_of_no_draw := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev frameRecordCount_positive := @scheduler_frame_normalization_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev lastRemovalRank_eq_zero := @scheduler_frame_normalization_specifications.2.2.1

set_option linter.defProp false in
private abbrev decodeEdits_frame_at := @scheduler_edit_dispatch_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev childDeletionCode_correct := @scheduler_edit_dispatch_specifications.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev schedulerPadded_calibration := @scheduler_calibration_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReplay_calibration_instruction := @scheduler_calibration_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerCalibrationFrame.trans := @scheduler_calibration_specifications.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.preserve_coordinator := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.unchanged := @scheduler_ledger_invariant_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerAbsoluteCore_run := @scheduler_online_block_specifications.1

set_option linter.defProp false in
private abbrev ChildInputArrays.preserve_input := @scheduler_child_input_specifications.{0, 0}.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev StoredChild.preserve_bank := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev StoredChild.same_banks := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerMount_correct := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev LedgerCycle.mountedEdit_congr := @scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev LedgerCycle.mountedEdit_empty := @scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev LedgerNode.mountedEdit_above := @scheduler_ledger_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev LedgerNode.mountedEdit_ne_link := @scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev LedgerNode.mountedEdit_owner_ne_link := @scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev mountedEdit_ledgerRowAddress_field := @scheduler_ledger_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev mountedEdit_ledgerRowAddress_injective := @scheduler_ledger_specifications.1

set_option linter.defProp false in
private abbrev mountedEdit_ledger_address_outside_io := @scheduler_ledger_specifications.2.2.1

set_option linter.defProp false in
private abbrev mountedEdit_ledger_tables_disjoint := @scheduler_ledger_specifications.2.1

set_option linter.defProp false in
private abbrev mountedEdit_contextAddress_injective := @scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.1

set_option linter.defProp false in
private abbrev mountedEdit_le_contextAddress := @scheduler_memory_kernel_specifications.{0, 0, 0, 0}.1

set_option linter.defProp false in
private abbrev bernsteinGuardedBlock_transfer := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein_no_draw_prefix := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev mountedEdit_embedCoreBlock_liveRun := @instruction_block_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev mountedEdit_relocateBranch_add := @instruction_block_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev pieceDirectoryAddress_injective := @scheduler_directory_specifications.1

set_option linter.defProp false in
private abbrev restoreChildRegistersCode_length := @child_register_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerChildHeight_correct := @scheduler_indexed_reconciliation_specifications.1

set_option linter.defProp false in
private abbrev schedulerSelectPiece_online := @scheduler_frame_handler_specifications.2.1

set_option linter.defProp false in
private abbrev schedulerBirthLaunch_ready := @scheduler_birth_launch_specifications.2.2

private theorem administrative_work {s u t : InteractionState} {a b : ℕ}
    (first : u = {s with machine := u.machine,work := s.work+a})
    (second : t = {u with machine := t.machine,work := u.work+b}) :
    t = {s with machine := t.machine,work := s.work+(b+a)} := by
  calc
    t = {u with machine := t.machine,work := u.work+b} := second
    _ = _ := by rw [first]; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem schedulerSelectPiece_length (base : ℕ) :
    (schedulerSelectPiece base).length = 16 := rfl

private noncomputable def SchedulerLiveLedger.erase {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (selected : PieceBatch) (member : selected ∈ batches) (id : ℕ)
    (child : InteractionState) (buffer : ArithmeticState)
    (nextNodes : ℕ → List ℕ) (nextRows : ℕ → ℕ → Option Edge)
    (resolved : nextRows = Function.update live.rows (live.slot selected.start.key)
      (fun i => (readOutput child.machine)[i]?.bind (contractedRow selected.checkpoint)))
    (ledger : SchedulerLedgerContents t nextRows nextNodes)
    (directory : ∀ k, t.nm (pieceContextAddress t k) = live.slot k)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (next : t.nr 59 = s.nr 59)
    (delivered : child.G = (eraseFromPiece selected.checkpoint id).live)
    (stored : StoredChild regs (atContext t (live.slot selected.start.key)) child.machine)
    (otherStored : ∀ b ∈ batches, b.start.key ≠ selected.start.key →
      StoredChild regs (atContext t (live.slot b.start.key)) (live.paused b.start.key).machine)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead (atContext t (live.slot selected.start.key))+j.val) =
      buffer.nr (childMetadataRegisters[j.val]'j.isLt))
    (otherMetadata : ∀ b ∈ batches, b.start.key ≠ selected.start.key → ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        (live.buffers b.start.key).nr (childMetadataRegisters[j.val]'j.isLt)) :
    SchedulerLiveLedger regs (advancePieceBatches batches (.eraseEdge selected.start.key id)) t := by
  let key := selected.start.key
  let edit (b : PieceBatch) := if b.start.key = key then {b with erasedRev := id::b.erasedRev} else b
  let paused := Function.update live.paused key child
  let buffers := Function.update live.buffers key buffer
  have sameKey (b : PieceBatch) : (edit b).start.key = b.start.key := by dsimp [edit]; split <;> rfl
  have selected_at (b : PieceBatch) (hb : b ∈ batches) (same : b.start.key = key) : b = selected :=
    List.inj_on_of_nodup_map live.keys hb member same
  have differentSlot (b : PieceBatch) (hb : b ∈ batches) (other : b.start.key ≠ key) :
      live.slot b.start.key ≠ live.slot key := by
    intro eq
    exact other (congrArg (fun b : PieceBatch => b.start.key) (List.inj_on_of_nodup_map live.slots hb member eq))
  change SchedulerLiveLedger regs (batches.map edit) t
  refine {
    slot := live.slot
    paused := paused
    buffers := fun k => {buffers k with nm := t.nm,rm := t.rm,nr := Function.update (buffers k).nr 56 (t.nr 56)}
    rows := nextRows
    nodes := nextNodes
    directory := directory
    keys := by simpa [List.map_map,Function.comp_def,sameKey] using live.keys
    slots := by simpa [List.map_map,Function.comp_def,sameKey] using live.slots
    absent := ?_
    allocated := ?_
    nextFits := by rw [next,bits]; exact live.nextFits
    children := ?_
    metadata := ?_
    bufferBanks := fun _ _ => ⟨rfl,rfl,by simp⟩
    graph := ?_
    projected := ?_
    inactive := ?_
    ledger := ledger }
  · intro k cannot
    exact live.absent k (fun b hb => by simpa [sameKey] using cannot (edit b) (List.mem_map_of_mem hb))
  · intro b hb
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    simpa only [sameKey,next] using live.allocated before beforeMem
  · intro b hb
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    rw [sameKey]
    by_cases h : before.start.key = key
    · simpa [paused,h,key] using stored
    · simpa [paused,Function.update_of_ne h] using otherStored before beforeMem h
  · intro b hb j
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    have protect : childMetadataRegisters[j.val]'j.isLt ≠ 56 := by fin_cases j <;> decide
    rw [sameKey]
    by_cases h : before.start.key = key
    · simpa [buffers,h,key,Function.update_of_ne protect] using metadata j
    · simpa [buffers,Function.update_of_ne h,Function.update_of_ne protect] using otherMetadata before beforeMem h j
  · intro b hb
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    rw [sameKey]
    by_cases h : before.start.key = key
    · have same := selected_at before beforeMem h
      subst before
      simpa [paused,edit,key,PieceBatch.checkpoint] using delivered
    · simpa [paused,edit,h,Function.update_of_ne h] using live.graph before beforeMem
  · intro b hb i
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    rw [sameKey,resolved]
    by_cases h : before.start.key = key
    · have same := selected_at before beforeMem h
      subst before
      simp [paused,edit,key,PieceBatch.checkpoint,contractedRow,eraseFromPiece] <;> rfl
    · have different : live.slot before.start.key ≠ live.slot selected.start.key := differentSlot before beforeMem h
      rw [Function.update_of_ne different]
      simpa [paused,edit,h,Function.update_of_ne h] using live.projected before beforeMem i
  · intro ctx absent i
    have cannot : ∀ b ∈ batches, live.slot b.start.key ≠ ctx := by
      intro b hb
      simpa only [sameKey] using absent (edit b) (List.mem_map_of_mem hb)
    simpa [resolved,Function.update_of_ne (cannot selected member).symm] using live.inactive ctx cannot i

private noncomputable def SchedulerLiveLedger.birth {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (key : ℕ) (parents : List ℕ) (edges : Graph)
    (child : InteractionState) (buffer : ArithmeticState)
    (nextNodes : ℕ → List ℕ) (nextRows : ℕ → ℕ → Option Edge)
    (fresh : ∀ b ∈ batches, b.start.key ≠ key)
    (resolved : nextRows = Function.update live.rows (s.nr 59)
      (fun i => (readOutput child.machine)[i]?.bind (projectLedgerEdge parents)))
    (ledger : SchedulerLedgerContents t nextRows nextNodes)
    (directory : ∀ k, t.nm (pieceContextAddress t k) = Function.update live.slot key (s.nr 59) k)
    (next : t.nr 59 = s.nr 59+1) (room : t.nr 59 ≤ 2^t.nr 2) (positive : 2 ≤ s.nr 59)
    (delivered : child.G = edges)
    (stored : StoredChild regs (atContext t (s.nr 59)) child.machine)
    (otherStored : ∀ b ∈ batches,
      StoredChild regs (atContext t (live.slot b.start.key)) (live.paused b.start.key).machine)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead (atContext t (s.nr 59))+j.val) =
      buffer.nr (childMetadataRegisters[j.val]'j.isLt))
    (otherMetadata : ∀ b ∈ batches, ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        (live.buffers b.start.key).nr (childMetadataRegisters[j.val]'j.isLt)) :
    SchedulerLiveLedger regs (advancePieceBatches batches (.create key parents edges)) t := by
  let born := initialPieceBatch (newPiece key parents edges)
  let slot := Function.update live.slot key (s.nr 59)
  let paused := Function.update live.paused key child
  let buffers := Function.update live.buffers key buffer
  have bornKey : born.start.key = key := rfl
  have bornCtx : slot born.start.key = s.nr 59 := by simp [bornKey,slot]
  have previous (b : PieceBatch) (hb : b ∈ batches) : slot b.start.key = live.slot b.start.key :=
    Function.update_of_ne (fresh b hb) _ _
  change SchedulerLiveLedger regs (born::batches) t
  refine {
    slot := slot
    paused := paused
    buffers := fun k => {buffers k with nm := t.nm,rm := t.rm,nr := Function.update (buffers k).nr 56 (t.nr 56)}
    rows := nextRows
    nodes := nextNodes
    directory := directory
    keys := ?_
    slots := ?_
    absent := ?_
    allocated := ?_
    nextFits := room
    children := ?_
    metadata := ?_
    bufferBanks := fun _ _ => ⟨rfl,rfl,by simp⟩
    graph := ?_
    projected := ?_
    inactive := ?_
    ledger := ledger }
  · simp only [List.map_cons,List.nodup_cons,bornKey]
    exact ⟨by rintro h; obtain ⟨b,hb,eq⟩ := List.mem_map.mp h; exact fresh b hb eq,live.keys⟩
  · simp only [List.map_cons,List.nodup_cons,bornCtx]
    rw [show (batches.map fun b => slot b.start.key) = (batches.map fun b => live.slot b.start.key) from
      List.map_congr_left previous]
    exact ⟨by rintro h; obtain ⟨b,hb,eq⟩ := List.mem_map.mp h; have := (live.allocated b hb).2; omega,live.slots⟩
  · intro k absent
    have ne : k ≠ key := fun same => absent born (by simp) (bornKey.trans same.symm)
    change Function.update live.slot key (s.nr 59) k = 0
    rw [Function.update_of_ne ne]
    exact live.absent k (fun b hb => absent b (List.mem_cons_of_mem _ hb))
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [bornCtx,next]
      omega
    · rw [previous b hb,next]
      exact ⟨(live.allocated b hb).1,(live.allocated b hb).2.trans (by omega)⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [bornCtx]
      simpa [bornKey,paused] using stored
    · simpa [previous b hb,paused,Function.update_of_ne (fresh b hb)] using otherStored b hb
  · intro b hb j
    have protect : childMetadataRegisters[j.val]'j.isLt ≠ 56 := by fin_cases j <;> decide
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [bornCtx]
      simpa [bornKey,buffers,Function.update_of_ne protect] using metadata j
    · simpa [previous b hb,buffers,Function.update_of_ne protect,Function.update_of_ne (fresh b hb)] using otherMetadata b hb j
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · simpa [born,bornKey,paused,initialPieceBatch,newPiece,PieceBatch.checkpoint] using delivered
    · simpa [paused,Function.update_of_ne (fresh b hb)] using live.graph b hb
  · intro b hb i
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [bornCtx]
      simp [resolved,bornKey,paused,born,initialPieceBatch,newPiece,PieceBatch.checkpoint,contractedRow] <;> rfl
    · have different : live.slot b.start.key ≠ s.nr 59 := Nat.ne_of_lt (live.allocated b hb).2
      simpa [resolved,previous b hb,paused,Function.update_of_ne different,Function.update_of_ne (fresh b hb)] using
        live.projected b hb i
  · intro ctx absent i
    have newAway : ctx ≠ s.nr 59 := fun equal => absent born (by simp) (bornCtx.trans equal.symm)
    rw [resolved,Function.update_of_ne newAway]
    exact live.inactive ctx (fun b hb => by simpa [previous b hb] using absent b (List.mem_cons_of_mem _ hb)) i

private theorem frameRemovalAddress_ne_directory (s : ArithmeticState) (key index : ℕ) :
    frameRemovalAddress (s.nr 2) (s.nr 56) key ≠ pieceDirectoryAddress s index := by
  intro collision
  have positive : 0 < 2^(s.nr 2) := by positivity
  have eq := (mountedEdit_contextAddress_injective positive positive collision).2
  change s.nr 56+8*key+7 = s.nr 56+2*index at eq
  omega

private theorem frameRemovalAddress_separate (s : ArithmeticState) (key nodeSlot row field i ctx cell : ℕ)
    (active : 0 < ctx) (fits : ctx < 2^s.nr 2) :
    let a := frameRemovalAddress (s.nr 2) (s.nr 56) key
    a ≠ pieceDirectoryAddress s i ∧
    a ≠ ledgerRowAddress (s.nr 2) (s.nr 56) nodeSlot row field ∧
    a ≠ ledgerOwnerAddress (s.nr 2) (s.nr 56) i ∧
    a ≠ ledgerLogAddress (s.nr 2) (s.nr 56) i ∧
    a ≠ contextAddress (s.nr 2) ctx (s.nr 56+cell) := by
  have pos : 0 < 2^s.nr 2 := by positivity
  dsimp only
  refine ⟨frameRemovalAddress_ne_directory s key i,?_,?_,?_,?_⟩
  · intro collision
    have eq := (mountedEdit_contextAddress_injective pos pos collision).2
    change s.nr 56+8*key+7 = s.nr 56+32*contextAddress (s.nr 2) nodeSlot row+8*field+1 at eq
    omega
  · intro collision
    have eq := (mountedEdit_contextAddress_injective pos pos collision).2
    change s.nr 56+8*key+7 = s.nr 56+8*i+3 at eq
    omega
  · intro collision
    have eq := (mountedEdit_contextAddress_injective pos pos collision).2
    change s.nr 56+8*key+7 = s.nr 56+8*i+5 at eq
    omega
  · intro collision
    have eq := (mountedEdit_contextAddress_injective pos fits collision).1
    omega

private theorem schedulerResume_online (P pre post : OnlineProgram) (before after : List ℕ) (target n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (resumeDispatchCode pre.length (before++target::after)).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (saved : s.machine.nr 54 = target) (smaller : ∀ address ∈ before, address < target) :
    let ticks := 2*before.length+3
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = target ∧ t.machine.halted = false ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j ≠ 55, t.machine.nr j = s.machine.nr j) := by
  subst P
  let pad := List.replicate pre.length ArithmeticInstruction.halt
  have length : pad.length = pre.length := List.length_replicate
  have arrived := resumeDispatchCode_correct pad before after target s.machine (pc.trans length.symm) live saved smaller
  dsimp only at arrived ⊢
  rw [length] at arrived
  obtain ⟨target',alive,nat,real,reals,keep⟩ := arrived
  rw [schedulerAbsoluteCore_run pre post _ n m T ε G S ω s _ running alive]
  exact ⟨rfl,target',alive,nat,real,reals,keep⟩

private theorem schedulerMount_online (P pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (child : ArithmeticState)
    (layout : P = pre ++ (schedulerMountCode pre.length regs).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stored : StoredChild regs s.machine child) (supported : RegistersSupported regs (activeChildState s.machine 0)) :
    let ticks := 24+regs.length*(4*s.machine.nr 2+11)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+24+14*regs.length ∧ t.machine.halted = false ∧ activeChildState t.machine child.pc = child ∧
    (∀ j : Fin 9, t.machine.nr (childMetadataRegisters[j.val]'j.isLt) = s.machine.nm (metadataHead s.machine+j.val)) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 10 ≤ j ∧ j < 64 → j ∉ childMetadataRegisters → t.machine.nr j = s.machine.nr j) ∧
    t.machine.rr 62 = s.machine.rr 62 := by
  subst P
  let pad := List.replicate pre.length ArithmeticInstruction.halt
  have length : pad.length = pre.length := List.length_replicate
  have mounted := schedulerMount_correct pad [] regs s.machine child (pc.trans length.symm) live stored supported
  dsimp only at mounted ⊢
  rw [length,List.append_nil] at mounted
  obtain ⟨target,stillLive,view,metadata,nat,real,keep,strength⟩ := mounted
  rw [schedulerAbsoluteCore_run pre post _ n m T ε G S ω s _ running stillLive]
  exact ⟨rfl,target,stillLive,view,metadata,nat,real,keep,strength⟩

private theorem schedulerDeletionInput_online (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre childDeletionCode post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    {cn cm : ℕ} {η : ℝ} {birth : Graph} {message : EncodedUpdate}
    (input : ChildInputArrays s.machine cn cm η birth message)
    (separate : s.machine.nr 17+s.machine.nr 21 ≤ s.machine.nr 19) (room : s.machine.nr 19+2 ≤ s.machine.nr 56) :
    let t := (onlineStep P n m 0 T ε G false S ω)^[6] s
    t = {s with machine := t.machine,work := s.work+6} ∧ t.machine.pc = pre.length+6 ∧ t.machine.halted = false ∧
    ChildInputArrays t.machine cn cm η birth ([1,s.machine.nr 15],[]) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ i, i < s.machine.nr 19 ∨ s.machine.nr 19+2 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 23 → j ≠ 24 → t.machine.nr j = s.machine.nr j) := by
  subst P
  let start := {s with machine := {s.machine with pc := 0}}
  have localInput : ChildInputArrays start.machine cn cm η birth message :=
    input.preserve_input (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨arrays,target,stillLive,real,reals,nat,keep⟩ :=
    childDeletionCode_correct start.machine rfl live localInput separate room
  have entered : {start with machine := shiftPC pre.length start.machine} = s := by
    change {s with machine := {s.machine with pc := pre.length+0}} = s
    rw [Nat.add_zero,← pc]
  have run := mountedEdit_embedCoreBlock_liveRun pre childDeletionCode post n m 0 T ε G false S ω start 6 running stillLive
  rw [entered] at run
  dsimp only
  rw [run]
  exact ⟨rfl,congrArg (pre.length+·) target,stillLive,
    arrays.preserve_input (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl),real,reals,nat,keep⟩

private theorem bernsteinResumeDispatch_control
    {P pre post : OnlineProgram} {before after : List ℕ} {target n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre ++ (resumeDispatchCode pre.length (before++target::after)).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (saved : s.machine.nr 54 = target) (ordered : ∀ j ∈ before, j < target) :
    let step := onlineStep P n m 0 T ε G false S ω
    let ticks := 2*before.length+3
    (step^[ticks] s).history.2.2 = s.history.2.2 ∧
      ∀ i < ticks, let q := step^[i] s
        pre.length ≤ q.machine.pc ∧
          q.machine.pc < pre.length+(resumeDispatchCode pre.length (before++target::after)).length := by
  let ticks := 2*before.length+3
  let pad : OnlineProgram := List.replicate pre.length (.core .halt)
  let code := (resumeDispatchCode pre.length (before++target::after)).map OnlineInstruction.core
  have padLength : pad.length = pre.length := List.length_replicate
  have guarded : bernsteinGuardedBlock pre.length code = pad++code := rfl
  have short := schedulerResume_online
    (pad++code) pad [] before after target n m T ε G S ω s
    (by simp [code,padLength]) (pc.trans padLength.symm) live running saved ordered
  dsimp only at short
  obtain ⟨status,_,endLive,_⟩ := short
  have endRunning := (congrArg InteractionState.done status).trans running
  have transfer := bernsteinGuardedBlock_transfer pre code post n m T ε G S ω s ticks
    (by rw [guarded]; exact endRunning) (by rw [guarded]; exact endLive)
  dsimp only
  rw [layout]
  refine ⟨?_,?_⟩
  · rw [transfer.1 ticks le_rfl,guarded]
    have history := congrArg (fun q : InteractionState => q.history.2.2) status
    exact history
  · simpa only [code,List.length_map] using transfer.2

private theorem SchedulerEraseMountTrace.routed
    {P : OnlineProgram} {bits savedRegs eraseStart eraseEnd resumeStart n m T mount selected slots root piece : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape} {s : InteractionState}
    {unread : Fin (slots+1) → BucketTape}
    (trace : SchedulerEraseMountTrace P bits savedRegs eraseStart eraseEnd resumeStart n m T mount selected ε G S ω s)
    (header : BernsteinQuiet P slots n m T ε G S (s,unread) (4*bits+38) [root,piece,resumeStart])
    (rootBefore : root < eraseStart) (rootBeforePiece : root < piece) (pieceAfter : eraseEnd ≤ piece)
    (beforeResume : piece < resumeStart) :
    BernsteinQuiet P slots n m T ε G S (s,unread) (schedulerEraseDeliveryTicks bits savedRegs)
      [root,piece,resumeStart] ∧
    BernsteinQuiet P slots n m T ε G S (s,unread) mount [root,piece] ∧
    ∀ i < mount, let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      q.machine.pc = resumeStart → q.machine.nr 1 = selected := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  let raw := onlineStep P n m 0 T ε G false S ω
  have run (i : ℕ) (hi : i ≤ mount) : step^[i] (s,unread) = (raw^[i] s,unread) :=
    schedulerRouted_of_no_draw slots P n m T ε G S s unread ω i
      (bernstein_no_draw_prefix P n m T ε G S ω s trace.unchanged i hi)
  have quiet (i : ℕ) (hi : i ≤ mount) :
      (step^[i] (s,unread)).2 = unread ∧ (step^[i] (s,unread)).1.history.2.2 = s.history.2.2 := by
    rw [run i hi]
    exact ⟨rfl,bernstein_no_draw_prefix P n m T ε G S ω s trace.unchanged i hi⟩
  have beforeDelivery : BernsteinQuiet P slots n m T ε G S (s,unread)
      (schedulerEraseDeliveryTicks bits savedRegs) [root,piece,resumeStart] := by
    constructor
    · exact fun i hi => quiet i (hi.trans trace.delivery_le)
    · intro i hi
      by_cases early : i < 4*bits+38
      · exact header.avoid i early
      change (step^[i] (s,unread)).1.machine.pc ∉ [root,piece,resumeStart]
      rw [run i (hi.le.trans trace.delivery_le)]
      obtain ⟨lo,up⟩ := trace.handler i (Nat.le_of_not_gt early) hi
      change eraseStart ≤ (raw^[i] s).machine.pc at lo
      change (raw^[i] s).machine.pc < eraseEnd at up
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
  refine ⟨beforeDelivery,⟨quiet,?_⟩,?_⟩
  · intro i hi
    change (step^[i] (s,unread)).1.machine.pc ∉ [root,piece]
    by_cases early : i < schedulerEraseDeliveryTicks bits savedRegs
    · exact fun seen => beforeDelivery.avoid i early (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at seen ⊢
        exact seen.elim Or.inl (fun atPiece => Or.inr (Or.inl atPiece)))
    rw [run i hi.le]
    have lo := (trace.dispatch i (Nat.le_of_not_gt early) hi).1
    change resumeStart ≤ (raw^[i] s).machine.pc at lo
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · intro i hi
    change (step^[i] (s,unread)).1.machine.pc = resumeStart → _
    intro atResume
    by_cases early : i < schedulerEraseDeliveryTicks bits savedRegs
    · exact (beforeDelivery.avoid i early (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_singleton.mpr atResume)))).elim
    rw [run i hi.le]
    exact (trace.dispatch i (Nat.le_of_not_gt early) hi).2

private theorem schedulerMonitor_next_private_yield (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ)
    (selected : Fin (slots+1)) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    let state i := (routed^[i] (s,unreadActivationTapes full seen)).1
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) full
    (∀ i < ticks, (state i).machine.pc ≠ decomposition ∧ (state i).machine.pc ≠ piece) →
    ((state ticks).machine.pc = decomposition ∨ (state ticks).machine.pc = piece) →
    schedulerActiveSlot slots (state ticks) = selected →
    (monitor^[ticks+1] ((s,yields),seen)).1.2 = Function.update yields selected (yields selected+1) := by
  classical
  dsimp only
  intro earlier arrived selectedAt
  funext slot
  let visit := if slot = selected then some ticks else none
  have measured := schedulerMonitor_yield_visit slots decomposition piece P n m T ε G S full s
    yields seen slot (ticks+1) visit
  rw [measured]
  · by_cases equal : slot = selected
    · subst slot
      simp [visit,show ticks < ticks+1 by omega]
    · simp [visit,equal]
  · intro i hi
    have tapeView := routedReadRun_tape_view (schedulerDrawStates P)
      (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q)
      (schedulerActiveSlot slots) full s seen i
    dsimp only at tapeView
    rw [← congrArg Prod.fst tapeView]
    by_cases before : i < ticks
    · obtain ⟨root,piece⟩ := earlier i before
      have ne : ticks ≠ i := by omega
      by_cases equal : slot = selected <;> simp [schedulerPauseEvent,root,piece,visit,equal,ne]
    · have atEnd : i = ticks := by omega
      subst i
      change _ ∈ schedulerPauseEvent decomposition piece at arrived
      by_cases equal : slot = selected
      · simp [visit,arrived,selectedAt,equal]
      · simp [visit,arrived,selectedAt,equal,Ne.symm equal]

private theorem schedulerMonitor_compiled_yield (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks start stop : ℕ)
    (selected : Fin (slots+1)) (rootOutside : decomposition < start ∨ stop ≤ decomposition)
    (pieceOutside : piece < start ∨ stop ≤ piece) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    let state i := (routed^[i] (s,unreadActivationTapes full seen)).1
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) full
    (∀ i < ticks, start ≤ (state i).machine.pc ∧ (state i).machine.pc < stop) →
    ((state ticks).machine.pc = decomposition ∨ (state ticks).machine.pc = piece) →
    schedulerActiveSlot slots (state ticks) = selected →
    (monitor^[ticks+1] ((s,yields),seen)).1.2 = Function.update yields selected (yields selected+1) := by
  dsimp only
  intro window arrived chosen
  apply schedulerMonitor_next_private_yield slots decomposition piece P n m T ε G S full s yields seen ticks selected
  · intro i hi
    obtain ⟨lower,upper⟩ := window i hi
    constructor
    · intro eq
      rw [eq] at lower upper
      rcases rootOutside with h|h <;> omega
    · intro eq
      rw [eq] at lower upper
      rcases pieceOutside with h|h <;> omega
  · exact arrived
  · exact chosen

private theorem schedulerDeletionTail_online (P pre post : OnlineProgram) (resume n m T childPC : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (schedulerChildHeightCode pre.length).map .core ++ resetStoreLogCode.map .core ++
      [.core (.natAdd 37 36 8),.core (.jump resume)] ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = resume ∧ t.machine.halted = false ∧
    t.machine.nr 37 = (readOutput (activeChildState s.machine childPC)).length ∧ t.machine.nr 40 = s.machine.nr 38 ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 9 ≤ j → j ≠ 36 → j ≠ 37 → j ≠ 40 → t.machine.nr j = s.machine.nr j) := by
  let advance := onlineStep P n m 0 T ε G false S ω
  let base := pre.length
  let localHeight := schedulerChildHeightCode 0
  let tail : List ArithmeticInstruction := resetStoreLogCode ++ [.natAdd 37 36 8,.jump resume]
  let front := pre ++ (schedulerChildHeightCode base).map OnlineInstruction.core
  let start := {s with machine := {s.machine with pc := 0}}
  let measured := (arithmeticStep localHeight)^[4*s.machine.nr 2+9] start.machine
  obtain ⟨atTail,alive,size,nat,real,reals,keep⟩ := schedulerChildHeight_correct start.machine rfl live childPC
  have frontLen : front.length = base+12 := by
    simp [front,base,schedulerChildHeightCode,relocateKernel,contextAddressCode]
  have relocation : localHeight.map (relocateBranch base) = schedulerChildHeightCode base := by
    simp only [localHeight,schedulerChildHeightCode,relocateKernel,List.map_append,List.map_map,Function.comp_def,
      mountedEdit_relocateBranch_add,List.map_cons,List.map_nil,Nat.zero_add]
    rfl
  have heightLayout : embedCoreBlock pre localHeight (tail.map .core ++ post) = P := by
    rw [layout]
    simp only [embedCoreBlock,tail,List.map_append,List.map_map,List.map_cons,List.map_nil,
      Function.comp_def,← relocation,base,List.append_assoc]
  have entered : {start with machine := shiftPC base start.machine} = s := by
    change {s with machine := {s.machine with pc := base+0}} = s
    have baseAt : base = s.machine.pc := pc.symm
    rw [Nat.add_zero,baseAt]
  have measure := mountedEdit_embedCoreBlock_liveRun pre localHeight (tail.map .core ++ post) n m 0 T ε G false S ω start
    (4*s.machine.nr 2+9) running alive
  rw [heightLayout,entered] at measure
  let u := {s with machine := shiftPC base measured,work := s.work+(4*s.machine.nr 2+9)}
  let pad := List.replicate front.length ArithmeticInstruction.halt
  let code := pad++tail
  have atCode (i : ℕ) : code[front.length+i]? = tail[i]? := by
    rw [List.getElem?_append_right (by simp [code,pad]),List.length_replicate,Nat.add_sub_cancel_left]
  have a : code[front.length]? = some (.natConst 8 0) := by simpa using (atCode 0).trans (by rfl)
  have b : code[front.length+1]? = some (.natAdd 40 38 8) := (atCode 1).trans rfl
  have c : code[front.length+2]? = some (.natAdd 37 36 8) := (atCode 2).trans rfl
  have d : code[front.length+3]? = some (.jump resume) := (atCode 3).trans rfl
  let finalRegs := Function.update (Function.update (Function.update measured.nr 8 0) 40 (measured.nr 38)) 37 (measured.nr 36)
  have changeRegs : (arithmeticStep code)^[4] u.machine = {measured with pc := resume,nr := finalRegs} := by
    have uAt : u.machine.pc = front.length := by rw [frontLen]; exact congrArg (base+·) atTail
    simp [arithmeticStep,Function.iterate_succ_apply',uAt,show u.machine.halted = false from alive,a,b,c,d,
      finalRegs,Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,alive⟩
  have shape : P = front ++ tail.map .core ++ post := by
    simpa only [front,tail,List.map_append,List.map_cons,List.map_nil,List.append_assoc] using layout
  have complete := schedulerAbsoluteCore_run front post tail n m T ε G S ω u 4 running
    (by rw [changeRegs]; exact alive)
  dsimp only at complete
  rw [← shape,changeRegs] at complete
  change let t := advance^[4*s.machine.nr 2+13] s; _
  dsimp only
  rw [show 4*s.machine.nr 2+13 = 4+(4*s.machine.nr 2+9) by omega,Function.iterate_add_apply advance 4,
    show advance^[4*s.machine.nr 2+9] s = u from measure,complete]
  refine ⟨?_,rfl,alive,?_,?_,nat,real,reals,?_⟩
  · have time : s.work+(4*s.machine.nr 2+9)+4 = s.work+(4+(4*s.machine.nr 2+9)) := by omega
    change {s with machine := _,work := s.work+(4*s.machine.nr 2+9)+4} =
      {s with machine := _,work := s.work+(4+(4*s.machine.nr 2+9))}
    rw [time]
  · change finalRegs 37 = _
    rw [show finalRegs 37 = measured.nr 36 from Function.update_self _ _ _]
    exact size
  · change finalRegs 40 = _
    simp only [finalRegs,Function.update_of_ne (by decide : (40 : ℕ) ≠ 37),Function.update_self]
    exact keep 38 (by decide) (by decide)
  · intro j safe ne36 ne37 ne40
    have ne8 : j ≠ 8 := by omega
    change finalRegs j = _
    simp only [finalRegs,Function.update_of_ne ne8,Function.update_of_ne ne37,Function.update_of_ne ne40]
    exact keep j (by omega) ne36

private theorem schedulerErase_resumeChild (P pre post resumePre resumePost : OnlineProgram)
    (before after : List ℕ) (target n m T cn cm : ℕ) (regs : List (Bool × ℕ)) (ε η : ℝ)
    (G birth : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (child : ArithmeticState)
    (layout : P = pre ++ schedulerEraseCode pre.length resumePre.length regs ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (slot : ℕ) (lookup : s.machine.nm (pieceContextAddress s.machine (s.machine.nr 27)) = slot)
    (allocated : 0 < slot ∧ slot < 2^s.machine.nr 2)
    (stored : StoredChild regs (atContext s.machine slot) child)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (buffers : ArithmeticState)
    {old : EncodedUpdate} (input : ChildInputArrays buffers cn cm η birth old)
    (metadata : ∀ j : Fin 9, s.machine.nm (metadataHead (atContext s.machine slot)+j.val) =
      buffers.nr (childMetadataRegisters[j.val]'j.isLt))
    (saved : buffers.nr 54 = target) (floor : buffers.nr 56 = s.machine.nr 56)
    (nat : buffers.nm = s.machine.nm) (real : buffers.rm = s.machine.rm)
    (separate : buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19) (room : buffers.nr 19+2 ≤ buffers.nr 56)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2) :
    let deliveryTicks := (4*s.machine.nr 2+13)+(6+((24+regs.length*(4*s.machine.nr 2+11))+(4*s.machine.nr 2+13)))
    let delivery := (onlineStep P n m 0 T ε G false S ω)^[deliveryTicks] s
    (delivery.machine.pc = resumePre.length ∧ delivery.done = false ∧ delivery.machine.halted = false ∧
      delivery.machine.nr 1 = slot ∧ ChildInputArrays delivery.machine cn cm η birth ([1,s.machine.nr 15],[]) ∧
      delivery.history.2.2 = s.history.2.2 ∧ delivery.machine.nr 54 = target) ∧
    (P = resumePre ++ (resumeDispatchCode resumePre.length (before++target::after)).map .core ++ resumePost →
      (∀ address ∈ before, address < target) →
    let ticks := (2*before.length+3)+((4*s.machine.nr 2+13)+(6+
      ((24+regs.length*(4*s.machine.nr 2+11))+(4*s.machine.nr 2+13))))
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = target ∧ t.machine.halted = false ∧
    activeChildState t.machine child.pc = child ∧
    ChildInputArrays t.machine cn cm η birth ([1,s.machine.nr 15],[]) ∧ ChildLogConfigured t.machine ∧
    t.machine.nr 40 = t.machine.nr 38 ∧
    t.machine.nr 37 = (readOutput child).length ∧ t.machine.nr 1 = slot ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 19 = buffers.nr 19 ∧
    (∀ j, j ∈ ([28,38,41,56,57,58,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ i, i < buffers.nr 19 ∨ buffers.nr 19+2 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr 62 = s.machine.rr 62 ∧
    (∀ j, 17 ≤ j → j ≤ 22 → t.machine.nr j = buffers.nr j)) := by
  let run := onlineStep P n m 0 T ε G false S ω
  let a := 4*s.machine.nr 2+13
  let b := 24+regs.length*(4*s.machine.nr 2+11)
  let c := 2*before.length+3
  let u := run^[a] s
  let v := run^[b] u
  let w := run^[6] v
  let q := run^[a] w
  let t := run^[c] q
  let select := schedulerSelectPiece pre.length
  let mountPre := pre ++ select
  let mount := (schedulerMountCode mountPre.length regs).map OnlineInstruction.core
  let deletePre := mountPre ++ mount
  let tailPre := deletePre ++ childDeletionCode.map OnlineInstruction.core
  let tail := (schedulerChildHeightCode tailPre.length).map OnlineInstruction.core ++ resetStoreLogCode.map .core ++
    [.core (.natAdd 37 36 8),.core (.jump resumePre.length)] ++ post
  have mountLen : mountPre.length = pre.length+16 := by simp [mountPre,select,schedulerSelectPiece_length]
  have deleteLen : deletePre.length = mountPre.length+24+14*regs.length := by
    have metadataLength : (metadataCode false).length = 24 := rfl
    simp [deletePre,mount,schedulerMountCode,metadataLength,restoreChildRegistersCode_length,Nat.add_assoc]
  have tailLen : tailPre.length = deletePre.length+6 := by simp [tailPre,childDeletionCode]
  have shape : P = tailPre ++ tail := by
    rw [layout]
    simp [schedulerEraseCode,tailPre,deletePre,mountPre,mount,select,tail,Nat.add_assoc,List.append_assoc]
  have selectLayout : P = pre ++ schedulerSelectPiece pre.length ++ (mount++childDeletionCode.map .core++tail) := by
    simpa only [tailPre,deletePre,mountPre,select,List.append_assoc] using shape
  obtain ⟨uStatus,uPC,uLive,_,_,uSlot,uNat,uReal,uReals,uBits,uKeep⟩ := schedulerSelectPiece_online
    P pre (mount++childDeletionCode.map .core++tail) n m T ε G S ω s selectLayout pc live running
  rw [lookup] at uSlot
  have uSlotAt : u.machine.nr 1 = slot := uSlot
  have uRunning : u.done = false := (congrArg InteractionState.done uStatus).trans running
  have storedU := stored.same_banks (t := u.machine) uSlotAt uBits
    (uKeep 56 (by decide) (by decide) (by decide)) uNat uReal
  have supportU : RegistersSupported regs (activeChildState u.machine 0) := by
    refine ⟨?_,?_⟩
    · intro r absent
      change u.machine.nr (childReg r) = 0
      rw [uKeep _ (by unfold childReg; omega) (by unfold childReg; omega) (by unfold childReg; omega)]
      exact supported.natural r absent
    · intro r absent
      change u.machine.rr (childReg r) = 0
      rw [uReals]
      exact supported.real r absent
  have mountLayout : P = mountPre ++ mount ++ (childDeletionCode.map .core++tail) := by
    simpa only [tailPre,deletePre,List.append_assoc] using shape
  have mountStep := schedulerMount_online P mountPre (childDeletionCode.map .core++tail) regs n m T ε G S ω u child
    mountLayout (uPC.trans mountLen.symm) uLive uRunning storedU supportU
  dsimp only at mountStep
  rw [uBits] at mountStep
  obtain ⟨vStatus,vPC,vLive,vView,vMetadata,vNat,vReal,vKeep,vStrength⟩ := mountStep
  have vBuffers (j : ℕ) (safe : 17 ≤ j ∧ j ≤ 24 ∨ j = 54) : v.machine.nr j = buffers.nr j := by
    have metaKeep : u.machine.nr 57 = s.machine.nr 57 := uKeep 57 (by decide) (by decide) (by decide)
    have h (i : Fin 9) : v.machine.nr (childMetadataRegisters[i.val]'i.isLt) =
        buffers.nr (childMetadataRegisters[i.val]'i.isLt) := by
      rw [vMetadata,show metadataHead u.machine = metadataHead (atContext s.machine slot) by
        simp only [metadataHead,atContext,uSlotAt,metaKeep,Function.update_self,
          Function.update_of_ne (by decide : (57 : ℕ) ≠ 1)],uNat,metadata]
    rcases safe with safe | rfl
    · obtain ⟨lo,hi⟩ := safe
      interval_cases j
      all_goals first | exact h 0 | exact h 1 | exact h 2 | exact h 3 | exact h 4 | exact h 5 | exact h 6 | exact h 7
    · exact h 8
  have vControl (j : ℕ) (safe : j = 2 ∨ 10 ≤ j ∧ j < 64) (outside : j ∉ childMetadataRegisters)
      (noDict : j ≠ 26) (noKey : j ≠ 27) : v.machine.nr j = s.machine.nr j := by
    rcases safe with eq | bounds
    · subst j
      exact (vKeep 2 (by decide) outside).trans uBits
    · exact (vKeep j (by omega) outside).trans (uKeep j (by omega) noDict noKey)
  have vBits := vControl 2 (by decide) (by decide) (by decide) (by decide)
  have vFloor : v.machine.nr 56 = buffers.nr 56 := (vControl 56 (by decide) (by decide) (by decide) (by decide)).trans floor.symm
  have vSlot : v.machine.nr 1 = slot := (vKeep 1 (by decide) (by decide)).trans uSlot
  have vId : v.machine.nr 15 = s.machine.nr 15 := vControl 15 (by decide) (by decide) (by decide) (by decide)
  have vInput : ChildInputArrays v.machine cn cm η birth old :=
    input.preserve_input (fun j h => vBuffers j (Or.inl h)) vFloor
      (fun i _ => congrFun (vNat.trans (uNat.trans nat.symm)) i)
      (fun i _ => congrFun (vReal.trans (uReal.trans real.symm)) i)
  have vRunning : v.done = false := (congrArg InteractionState.done vStatus).trans uRunning
  have deleteLayout : P = embedCoreBlock deletePre childDeletionCode tail := by
    simpa [embedCoreBlock,childDeletionCode,tailPre,relocateBranch,List.append_assoc] using shape
  obtain ⟨wStatus,wPC,wLive,wInput,wReal,wReals,wNat,wKeep⟩ :=
    schedulerDeletionInput_online P deletePre tail n m T ε G S ω v deleteLayout (vPC.trans deleteLen.symm) vLive
      vRunning vInput (by rw [vBuffers 17 (by decide),vBuffers 21 (by decide),vBuffers 19 (by decide)]; exact separate)
      (by rw [vBuffers 19 (by decide),vFloor]; exact room)
  have wBits := (wKeep 2 (by decide) (by decide) (by decide) (by decide)).trans vBits
  have wFloor := (wKeep 56 (by decide) (by decide) (by decide) (by decide)).trans vFloor
  have wSlot := (wKeep 1 (by decide) (by decide) (by decide) (by decide)).trans vSlot
  have wView : activeChildState w.machine child.pc = child := by
    have mountedView : activeChildState v.machine child.pc = child := vView
    rw [← mountedView]
    have natBanks : ∀ i, contextBankView w.machine.nm (v.machine.nr 56) (v.machine.nr 2) slot i =
        contextBankView v.machine.nm (v.machine.nr 56) (v.machine.nr 2) slot i := by
      intro i
      apply wNat
      right
      have before : v.machine.nr 19+2 ≤ v.machine.nr 56 := by rwa [vBuffers 19 (by decide),vFloor]
      exact before.trans ((Nat.le_add_right _ _).trans (mountedEdit_le_contextAddress _ _ _))
    have nr (i : ℕ) : w.machine.nr (childReg i) = v.machine.nr (childReg i) :=
      wKeep _ (by unfold childReg; omega) (by unfold childReg; omega) (by unfold childReg; omega) (by unfold childReg; omega)
    have widthAt : w.machine.nr 2 = v.machine.nr 2 := wKeep 2 (by decide) (by decide) (by decide) (by decide)
    have floorAt : w.machine.nr 56 = v.machine.nr 56 := wKeep 56 (by decide) (by decide) (by decide) (by decide)
    have realAt : w.machine.rm = v.machine.rm := wReal
    have realsAt : w.machine.rr = v.machine.rr := wReals
    have liveAt : w.machine.halted = v.machine.halted := wLive.trans vLive.symm
    have slotAt : w.machine.nr 1 = v.machine.nr 1 := wKeep 1 (by decide) (by decide) (by decide) (by decide)
    have vSlotAt : v.machine.nr 1 = slot := vSlot
    simp only [activeChildState,virtualState,liveAt,widthAt,floorAt,slotAt,vSlotAt,realAt,realsAt,natBanks,nr]
  have wRunning : w.done = false := (congrArg InteractionState.done wStatus).trans vRunning
  have resetRun := schedulerDeletionTail_online P tailPre post resumePre.length n m T child.pc ε G S ω w
    (by simpa only [tail,List.append_assoc] using shape)
    (wPC.trans tailLen.symm) wLive wRunning
  dsimp only at resetRun
  rw [wBits] at resetRun
  obtain ⟨qStatus,qPC,qLive,qHeight,qLog,qNat,qReal,qReals,qKeep⟩ := resetRun
  have qRunning : q.done = false := (congrArg InteractionState.done qStatus).trans wRunning
  have qSaved : q.machine.nr 54 = target := (qKeep 54 (by decide) (by decide) (by decide) (by decide)).trans
    ((wKeep 54 (by decide) (by decide) (by decide) (by decide)).trans ((vBuffers 54 (by decide)).trans saved))
  dsimp only
  constructor
  · change let delivery := run^[a+(6+(b+a))] s; _
    dsimp only
    rw [Function.iterate_add_apply run a,Function.iterate_add_apply run 6,Function.iterate_add_apply run b]
    refine ⟨qPC,qRunning,qLive,?_,?_,?_,qSaved⟩
    · exact (qKeep 1 (by decide) (by decide) (by decide) (by decide)).trans wSlot
    · rw [← vId]
      exact wInput.preserve_input (fun j hj => qKeep j (by omega) (by omega) (by omega) (by omega))
        (qKeep 56 (by decide) (by decide) (by decide) (by decide))
        (fun i _ => congrFun qNat i) (fun i _ => congrFun qReal i)
    · have state := administrative_work (administrative_work (administrative_work uStatus vStatus) wStatus) qStatus
      have sameHistory := congrArg (fun r : InteractionState => r.history.2.2) state
      exact sameHistory
  intro resumeLayout smaller
  obtain ⟨tStatus,tPC,tLive,tNat,tReal,tReals,tKeep⟩ :=
    schedulerResume_online P resumePre resumePost before after target n m T ε G S ω q resumeLayout qPC qLive
      qRunning qSaved smaller
  have tControl (j : ℕ) (safe : j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 24 ∧ j ≠ 23 ∧ j ≠ 24 ∨ j = 56 ∨ 64 ≤ j) :
      t.machine.nr j = w.machine.nr j :=
    (tKeep j (by omega)).trans (qKeep j (by omega) (by omega) (by omega) (by omega))
  have tArrays (j : ℕ) (safe : 17 ≤ j ∧ j ≤ 24) : t.machine.nr j = w.machine.nr j :=
    (tKeep j (by omega)).trans (qKeep j (by omega) (by omega) (by omega) (by omega))
  have tSlot := (tControl 1 (by omega)).trans wSlot
  have tBits := (tControl 2 (by omega)).trans wBits
  have tFloor := (tControl 56 (by omega)).trans wFloor
  have tView : activeChildState t.machine child.pc = child := by
    rw [← wView]
    have high (i : ℕ) := tControl (childReg i) (by unfold childReg; omega)
    have natAt : t.machine.nm = w.machine.nm := tNat.trans qNat
    have realAt : t.machine.rm = w.machine.rm := tReal.trans qReal
    have realsAt : t.machine.rr = w.machine.rr := tReals.trans qReals
    have liveAt : t.machine.halted = w.machine.halted := tLive.trans wLive.symm
    have tSlotAt : t.machine.nr 1 = w.machine.nr 1 := tControl 1 (by omega)
    have tBitsAt : t.machine.nr 2 = w.machine.nr 2 := tControl 2 (by omega)
    have tFloorAt : t.machine.nr 56 = w.machine.nr 56 := tControl 56 (by omega)
    simp only [activeChildState,virtualState,natAt,realAt,realsAt,liveAt,tSlotAt,tBitsAt,tFloorAt,high]
  have tInput : ChildInputArrays t.machine cn cm η birth ([1,s.machine.nr 15],[]) := by
    rw [← vId]
    exact wInput.preserve_input tArrays (tControl 56 (by omega)) (fun i _ => congrFun (tNat.trans qNat) i)
      (fun i _ => congrFun (tReal.trans qReal) i)
  have tLog : ChildLogConfigured t.machine := by
    refine ⟨by rw [tSlot]; exact allocated.1,?_,⟨0,?_⟩⟩
    · rw [tKeep 41 (by decide),qKeep 41 (by decide) (by decide) (by decide) (by decide),
        wKeep 41 (by decide) (by decide) (by decide) (by decide),vControl 41 (by decide) (by decide) (by decide) (by decide),tBits]
      exact logStride
    · rw [tKeep 40 (by decide),qLog,wKeep 38 (by decide) (by decide) (by decide) (by decide),
        vControl 38 (by decide) (by decide) (by decide) (by decide),tBits,tFloor,floor]
      exact logBase
  change let result := run^[c+(a+(6+(b+a)))] s; _
  dsimp only
  rw [Function.iterate_add_apply run c,Function.iterate_add_apply run a,Function.iterate_add_apply run 6,
    Function.iterate_add_apply run b]
  refine ⟨?_,tPC,tLive,tView,tInput,tLog,?_,?_,tSlot,tBits,?_,?_,?_,?_,?_,?_⟩
  · exact administrative_work (administrative_work (administrative_work
      (administrative_work uStatus vStatus) wStatus) qStatus) tStatus
  · rw [tKeep 40 (by decide),qLog,tKeep 38 (by decide),qKeep 38 (by decide) (by decide) (by decide) (by decide)]
  · rw [tKeep 37 (by decide),qHeight,wView]
  · exact (tArrays 19 (by decide)).trans
      ((wKeep 19 (by decide) (by decide) (by decide) (by decide)).trans (vBuffers 19 (by decide)))
  · intro j safe
    have allowed : 10 ≤ j ∧ j < 64 ∧ j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 23 ∧ j ≠ 24 ∧ j ≠ 26 ∧ j ≠ 27 ∧
        j ≠ 36 ∧ j ≠ 37 ∧ j ≠ 40 ∧ j ≠ 55 ∧ j ∉ childMetadataRegisters := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
      rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (tKeep j (by omega)).trans ((qKeep j (by omega) (by omega) (by omega) (by omega)).trans
      ((wKeep j (by omega) (by omega) (by omega) (by omega)).trans
        (vControl j (by omega) (by tauto) (by omega) (by omega))))
  · intro i hi
    rw [tNat,qNat,wNat i (by rwa [vBuffers 19 (by decide)]),vNat,uNat]
  · exact tReal.trans (qReal.trans (wReal.trans (vReal.trans uReal)))
  · exact (congrFun (tReals.trans (qReals.trans wReals)) 62).trans (vStrength.trans (congrFun uReals 62))
  · intro j lo hi
    have inRange : 17 ≤ j ∧ j ≤ 24 := by omega
    exact (tArrays j inRange).trans
      ((wKeep j (by omega) (by omega) (by omega) (by omega)).trans (vBuffers j (Or.inl (by omega))))

private theorem schedulerReplay_live_unmarked {regs : List (Bool × ℕ)}
    {entry childPC bits floor : ℕ} {rows : Graph} {scan : FrameScanState}
    {edit : PieceEdit} {rest : List PieceEdit} {s : InteractionState}
    (ready : SchedulerPassInvariant regs entry childPC bits 1 floor rows scan (edit::rest) s)
    (key : ℕ) (liveEdit : (∃ id, edit = .eraseEdge key id) ∨ ∃ parents edges, edit = .create key parents edges)
    (ranks : scan.ranks = fun k => lastRemovalRank k (edit::rest)) (survives : .remove key ∉ rest) :
    scan.ranks key = 0 ∧ s.machine.nm (frameRemovalAddress bits floor key) = 0 := by
  have unmarked : scan.ranks key = 0 := by
    rw [ranks,lastRemovalRank_eq_zero]
    rcases liveEdit with ⟨id,rfl⟩ | ⟨parents,edges,rfl⟩ <;> simpa using survives
  exact ⟨unmarked,(ready.table key).trans unmarked⟩

private theorem ledgerRow_ne_pieceContext (s : ArithmeticState) (ctx index field key : ℕ) :
    ledgerRowAddress (s.nr 2) (s.nr 56) ctx index field ≠ pieceContextAddress s key := by
  unfold pieceContextAddress pieceDirectoryAddress
  rw [show 2*(2*key) = 4*key by omega]
  exact (mountedEdit_ledger_tables_disjoint (s.nr 2) (s.nr 56) ctx index field 0 0 key).2.2.2

private theorem SchedulerLedgerContents.allocate {s t : ArithmeticState} {rows : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s rows nodes) (key : ℕ)
    (fits : s.nr 59 < 2^s.nr 2) (vacant : ∀ index, rows (s.nr 59) index = none)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (next : t.nr 59 = s.nr 59+1)
    (visible : readOutput t = readOutput s)
    (writes : let slot := s.nr 59
      let head := ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0
      let d := 8*2^s.nr 2
      let updated := Function.update (Function.update (Function.update s.nm
        (pieceContextAddress s key) slot) (head+d) head) (head+d+d) head
      ∀ i, s.nr 56 ≤ i → t.nm i = updated i) :
    SchedulerLedgerContents t rows (Function.update nodes (s.nr 59) []) := by
  let slot := s.nr 59
  let b := s.nr 2
  let low := s.nr 56
  let d := 8*2^b
  let pointer := pieceContextAddress s key
  let head := ledgerRowAddress b low slot 0 0
  let owner := ledgerOwnerAddress b low
  let out := Function.update (Function.update (Function.update s.nm pointer slot) (head+d) head) (head+d+d) head
  have count : t.nm 0 = s.nm 0 := by simpa [readOutput] using congrArg List.length visible
  have sentinel : LedgerNode b low head := ⟨slot,0,fits,rfl⟩
  have rowCell (ctx index : ℕ) (small : ctx < 2^b) :
      t.nm (ledgerRowAddress b low ctx index 0) = s.nm (ledgerRowAddress b low ctx index 0) := by
    let a := ledgerRowAddress b low ctx index 0
    have node : LedgerNode b low a := ⟨ctx,index,small,rfl⟩
    have noKey : a ≠ pointer := ledgerRow_ne_pieceContext s ctx index 0 key
    have one : a ≠ head+d := by simpa [d] using node.mountedEdit_ne_link sentinel (field := 1) (by decide) (by decide)
    have two : a ≠ head+d+d := by
      simpa [d,Nat.two_mul,Nat.add_assoc] using node.mountedEdit_ne_link sentinel (field := 2) (by decide) (by decide)
    rw [show t.nm a = out a from writes a node.mountedEdit_above]
    simp [out,Function.update_of_ne noKey,Function.update_of_ne one,Function.update_of_ne two]
    rfl
  have ownerCell (p : ℕ) : t.nm (owner p) = s.nm (owner p) := by
    have above : low ≤ owner p := by unfold owner ledgerOwnerAddress; exact mountedEdit_ledger_address_outside_io (by omega)
    have noKey : owner p ≠ pointer := by
      intro eq
      have h := (mountedEdit_contextAddress_injective (show 0 < 2^b by positivity) (show 0 < 2^b by positivity) eq).2
      change low+8*p+3 = low+2*(2*key) at h
      omega
    have one : owner p ≠ head+d := by simpa [d,owner] using sentinel.mountedEdit_owner_ne_link (field := 1) p
    have two : owner p ≠ head+d+d := by simpa [d,owner,Nat.two_mul,Nat.add_assoc] using sentinel.mountedEdit_owner_ne_link (field := 2) p
    rw [show t.nm (owner p) = out (owner p) from writes _ above]
    simp [out,Function.update_of_ne noKey,Function.update_of_ne one,Function.update_of_ne two]
  have initialized : LedgerCycle t.nm d head [] := by
    apply LedgerCycle.mountedEdit_empty
    · rw [show t.nm (head+d) = out (head+d) from writes _ (by have := sentinel.mountedEdit_above; omega)]
      have positive : 0 < d := by dsimp [d]; positivity
      have distinct : head+d ≠ head+d+d := by omega
      simp [out,Function.update_of_ne distinct]
    · rw [show t.nm (head+d+d) = out (head+d+d) from writes _ (by have := sentinel.mountedEdit_above; omega)]
      simp [out]
  refine ⟨?_,?_,?_,?_⟩
  · intro a i node
    rw [bits,floor] at node ⊢
    obtain ⟨ctx,index,small,rfl⟩ := node
    rw [rowCell _ _ small,ownerCell,count]
    exact book.positions _ i ⟨ctx,index,small,rfl⟩
  · intro ctx index small
    rw [bits] at small
    have old := book.rows ctx index small
    dsimp only
    rw [bits,floor]
    have same : t.nm (ledgerRowAddress (s.nr 2) (s.nr 56) ctx (index+1) 0) =
        s.nm (ledgerRowAddress (s.nr 2) (s.nr 56) ctx (index+1) 0) := rowCell ctx (index+1) small
    rw [same,visible]
    exact old
  · intro p hp
    rw [count] at hp
    obtain ⟨ctx,index,small,present,position⟩ := book.owners p hp
    refine ⟨ctx,index,by rwa [bits],present,?_⟩
    rw [bits,floor,show t.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (p+1)) = _ from ownerCell (p+1)]
    exact position
  · intro ctx lower upper
    rw [next] at upper
    dsimp only
    rw [bits,floor]
    by_cases fresh : ctx = slot
    · change ctx = s.nr 59 at fresh
      subst ctx
      simp only [Function.update_self]
      exact ⟨by simp,initialized,fun i => by simp [vacant],by simp⟩
    · have older : ctx < slot := by dsimp [slot] at fresh ⊢; omega
      obtain ⟨unique,cycle,member,known⟩ := book.ring ctx lower older
      rw [Function.update_of_ne (show ctx ≠ s.nr 59 from fresh)]
      refine ⟨unique,cycle.mountedEdit_congr ?_,member,known⟩
      intro a ha
      obtain ⟨i,eq⟩ : ∃ i, a = ledgerRowAddress b low ctx i 0 := by
        rcases List.mem_cons.mp ha with eq | member
        · exact ⟨0,eq⟩
        · obtain ⟨i,eq⟩ := known a member
          exact ⟨i+1,eq⟩
      have link (field : ℕ) (allowed : field < 4) :
          t.nm (ledgerRowAddress b low ctx i field) = s.nm (ledgerRowAddress b low ctx i field) := by
        let address := ledgerRowAddress b low ctx i field
        have beyond : low ≤ address := by unfold address ledgerRowAddress; exact mountedEdit_ledger_address_outside_io (by omega)
        have apart : address ≠ pointer := ledgerRow_ne_pieceContext s ctx i field key
        have separate (j : ℕ) (bound : j < 4) : address ≠ ledgerRowAddress b low slot 0 j := by
          intro equal
          exact fresh (mountedEdit_ledgerRowAddress_injective (older.trans fits) fits allowed bound equal).1
        have link1 : head+d = ledgerRowAddress b low slot 0 1 := (mountedEdit_ledgerRowAddress_field b low slot 0 0).symm
        have link2 : head+d+d = ledgerRowAddress b low slot 0 2 :=
          link1 ▸ (mountedEdit_ledgerRowAddress_field b low slot 0 1).symm
        have one : address ≠ head+d := link1 ▸ separate 1 (by decide)
        have two : address ≠ head+d+d := link2 ▸ separate 2 (by decide)
        rw [show t.nm address = out address from writes _ beyond]
        simp [out,Function.update_of_ne apart,Function.update_of_ne one,Function.update_of_ne two]
        rfl
      rw [eq]
      have first := mountedEdit_ledgerRowAddress_field b low ctx i 0
      have second := mountedEdit_ledgerRowAddress_field b low ctx i 1
      rw [first] at second
      exact ⟨first ▸ link 1 (by decide),second ▸ link 2 (by decide)⟩

private theorem schedulerBirth_registered (pre post : OnlineProgram) (entry n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (parents : List ℕ) (piece : Graph) (rows : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (payload : SchedulerBirthPayload s.machine parents piece)
    (positive : 2 ≤ s.machine.nr 59) (fits : s.machine.nr 59 < 2^s.machine.nr 2)
    (vacant : ∀ i, rows (s.machine.nr 59) i = none) (book : SchedulerLedgerContents s.machine rows nodes)
    (freshNat : contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (used : (true,2000) ∈ regs)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (space : 3*s.machine.nm 0 < s.machine.nr 58) :
    let P := pre ++ schedulerBirthLaunchCode pre.length entry regs ++ post
    let ticks := ((regs.length+1)*(4*s.machine.nr 2+11)+4)+
      ((12*s.machine.nr 2+45)+(7*parents.length+26*piece.length+43))
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = entry ∧ t.machine.halted = false ∧
    activeChildState t.machine 0 = {({} : ArithmeticState) with rr := Function.update (fun _ => 0) 2000 (s.machine.rr 62)} ∧
    ChildInputArrays t.machine parents.length piece.length (s.machine.rm (s.machine.nr 57)) piece ([],[]) ∧
    ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
    t.machine.nr 1 = s.machine.nr 59 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 59 = s.machine.nr 59+1 ∧ t.machine.nr 37 = 0 ∧
    t.machine.nr 28 = s.machine.nr 28+(parents.length+piece.length)*(3*s.machine.nr 12) ∧
    t.machine.nr 58 = s.machine.nr 58+childInputCells parents.length piece.length ∧
    ChildArray t.machine.nm (t.machine.nr 19+4) parents.length parents ∧
    t.machine.nr 19+4+parents.length ≤ s.machine.nr 56 ∧ s.machine.nr 58 ≤ t.machine.nr 19 ∧
    SchedulerLedgerContents t.machine rows (Function.update nodes (s.machine.nr 59) []) ∧
    (∀ j, j ∈ ([38,41,56,57,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ k, t.machine.nm (pieceContextAddress s.machine k) =
      Function.update (fun k => s.machine.nm (pieceContextAddress s.machine k)) (s.machine.nr 27) (s.machine.nr 59) k) ∧
    (∀ key, t.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key) =
      s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key)) ∧
    (∀ ctx < 2^s.machine.nr 2, 0 < ctx → ctx ≠ s.machine.nr 59 → ∀ i,
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
    (∀ i < s.machine.nr 58, t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    SchedulerBirthInputBlock (s.machine.nr 58) (s.machine.nr 58+childInputCells parents.length piece.length)
      parents.length t.machine := by
  have launched := schedulerBirthLaunch_ready pre post entry n m T regs ε G S ω s parents piece pc live running
    payload (by omega) fits freshNat freshReal supported used logBase logStride
  dsimp only at launched
  rw [payload.countParents,payload.countEdges] at launched
  obtain ⟨status,atChild,alive,sampler,arrays,log,logCursor,slot,bits,next,height,cursor,arena,labels,room,base,
    keep,low,high,strength,inputBlock⟩ := launched
  let head := ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 59) 0 0
  let d := 8*2^s.machine.nr 2
  let address := pieceContextAddress s.machine (s.machine.nr 27)
  let t := (onlineStep (pre++schedulerBirthLaunchCode pre.length entry regs++post) n m 0 T ε G false S ω)^[
    (regs.length+1)*(4*s.machine.nr 2+11)+4+((12*s.machine.nr 2+45)+(7*parents.length+26*piece.length+43))] s
  have same : readOutput t.machine = readOutput s.machine := by
    have count : t.machine.nm 0 = s.machine.nm 0 := (low 0 (by omega)).1
    simp only [readOutput,count]
    apply List.map_congr_left
    intro i used
    have small := List.mem_range.mp used
    rw [(low (3*i+1) (by omega)).1,(low (3*i+2) (by omega)).1,(low (3*i+3) (by omega)).1,
      (low i (by omega)).2]
  have updated := book.allocate (s.machine.nr 27) fits vacant bits (keep 56 (by decide)) next same (by
    dsimp only
    intro i above
    simpa only [logStride] using (high i above).1)
  have link1 : head+d = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 59) 0 1 := by
    exact (mountedEdit_ledgerRowAddress_field _ _ _ _ _).symm
  have link2 : head+d+d = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 59) 0 2 := by
    rw [link1]
    exact (mountedEdit_ledgerRowAddress_field _ _ _ _ 1).symm
  refine ⟨status,atChild,alive,sampler,arrays,log,logCursor,slot,bits,next,height,cursor,arena,labels,room,base,
    updated,keep,?_,?_,?_,low,strength,inputBlock⟩
  · intro key
    have above : s.machine.nr 56 ≤ pieceContextAddress s.machine key := by
      unfold pieceContextAddress pieceDirectoryAddress
      exact mountedEdit_ledger_address_outside_io (by omega)
    rw [(high _ above).1,logStride,link2,link1]
    have difference (field : ℕ) : pieceContextAddress s.machine key ≠
        ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 59) 0 field :=
      (ledgerRow_ne_pieceContext s.machine (s.machine.nr 59) 0 field key).symm
    rw [Function.update_of_ne (difference 2),Function.update_of_ne (difference 1)]
    by_cases same : key = s.machine.nr 27
    · simp [same]
    · have unique : pieceContextAddress s.machine key ≠ pieceContextAddress s.machine (s.machine.nr 27) := by
        intro equal
        have := pieceDirectoryAddress_injective s.machine equal
        exact same (by omega)
      simp [Function.update_of_ne unique,Function.update_of_ne same]
  · intro key
    have above : s.machine.nr 56 ≤ frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key := by
      unfold frameRemovalAddress
      exact mountedEdit_ledger_address_outside_io (by omega)
    rw [(high _ above).1,logStride,link2,link1]
    have away (field : ℕ) : frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key ≠
        ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 59) 0 field :=
      (frameRemovalAddress_separate s.machine key (s.machine.nr 59) 0 field 0 1 0 (by decide) (by omega)).2.1
    rw [Function.update_of_ne (away 2),Function.update_of_ne (away 1)]
    exact Function.update_of_ne (show _ ≠ pieceContextAddress s.machine (s.machine.nr 27) from
      frameRemovalAddress_ne_directory s.machine key (2*s.machine.nr 27)) _ _
  · intro ctx small positiveCtx different i
    let a := contextAddress (s.machine.nr 2) ctx (s.machine.nr 56+i)
    have above : s.machine.nr 56 ≤ a := by
      unfold a contextAddress
      have := Nat.le_mul_of_pos_right (s.machine.nr 56+i) (show 0 < 2^s.machine.nr 2 by positivity)
      omega
    obtain ⟨nat,real⟩ := high a above
    have noZero (base : ℕ) : a ≠ contextAddress (s.machine.nr 2) 0 base := by
      intro eq
      exact (Nat.ne_of_gt positiveCtx) (mountedEdit_contextAddress_injective small (by positivity) eq).1
    have away : a ≠ slotAddressOfRegister (atContext s.machine (s.machine.nr 59)) 2000 := by
      intro equal
      exact different (mountedEdit_contextAddress_injective small fits equal).1
    change t.machine.nm a = s.machine.nm a ∧ t.machine.rm a = s.machine.rm a
    rw [nat,real,logStride,link2,link1]
    have apartKey : a ≠ pieceContextAddress s.machine (s.machine.nr 27) := noZero _
    have apartLink (field : ℕ) : a ≠ ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 59) 0 field := noZero _
    rw [Function.update_of_ne (apartLink 2),Function.update_of_ne (apartLink 1),
      Function.update_of_ne apartKey,Function.update_of_ne away]
    exact ⟨rfl,rfl⟩

set_option maxHeartbeats 800000 in

private theorem schedulerReplay_mountBirth (P replayPre replayPost birthPre birthPost : OnlineProgram)
    (publish erase entry childPC bits floor n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (scan : FrameScanState)
    (key : ℕ) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (replayLayout : P = replayPre ++ (schedulerFrameReplayCode replayPre.length publish erase birthPre.length).map .core ++ replayPost)
    (birthLayout : P = birthPre ++ schedulerBirthLaunchCode birthPre.length entry regs ++ birthPost)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (positive : 2 ≤ s.machine.nr 59) (fits : s.machine.nr 59 < 2^bits)
    (freshNat : contextBankView s.machine.nm floor bits (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm floor bits (s.machine.nr 59) = fun _ => 0)
    (support : RegistersSupported regs
      (activeChildState ((onlineStep P n m 0 T ε G false S ω)^[4*bits+48] s).machine 0))
    (strength : ℝ)
    (strengthAtHeader : ((onlineStep P n m 0 T ε G false S ω)^[4*bits+48] s).machine.rr 62 = strength)
    (usesStrength : (true,2000) ∈ regs)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) (rootFits : 1 < 2^bits)
    (outputRoom : 3*s.machine.nm 0 < s.machine.nr 58) :
    let ticks := 4*bits+48+(((regs.length+1)*(4*bits+11)+4)+
      ((12*bits+45)+(7*parents.length+26*edges.length+43)))
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = entry ∧ t.machine.halted = false ∧
    activeChildState t.machine 0 = {({} : ArithmeticState) with rr := Function.update (fun _ => 0) 2000 strength} ∧
    ChildInputArrays t.machine parents.length edges.length (s.machine.rm (s.machine.nr 57)) edges ([],[]) ∧
    ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧ t.machine.nr 1 = s.machine.nr 59 ∧ t.machine.nr 2 = bits ∧
    t.machine.nr 59 = s.machine.nr 59+1 ∧ t.machine.nr 37 = 0 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    t.machine.nr 60 = frameRecordCount rest ∧ t.machine.nr 58 = s.machine.nr 58+childInputCells parents.length edges.length ∧
    ChildArray t.machine.nm (t.machine.nr 19+4) parents.length parents ∧
    t.machine.nr 19+4+parents.length ≤ floor ∧ s.machine.nr 58 ≤ t.machine.nr 19 ∧
    SchedulerLedgerContents t.machine ready.pieces.rows (Function.update ready.pieces.nodes (s.machine.nr 59) []) ∧
    (∀ j, j ∈ ([38,41,56,57,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ k, t.machine.nm (pieceContextAddress t.machine k) = Function.update ready.pieces.slot key (s.machine.nr 59) k) ∧
    (∀ k, t.machine.nm (frameRemovalAddress bits floor k) = s.machine.nm (frameRemovalAddress bits floor k)) ∧
    (∀ ctx < 2^bits, 0 < ctx → ctx ≠ s.machine.nr 59 → ∀ i,
      contextBankView t.machine.nm floor bits ctx i = contextBankView s.machine.nm floor bits ctx i ∧
      contextBankView t.machine.rm floor bits ctx i = contextBankView s.machine.rm floor bits ctx i) ∧
    (∀ i < s.machine.nr 58, t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    SchedulerMountedEdit bits floor rows rest s t ticks ∧ t.machine.rr 62 = s.machine.rr 62 ∧
    SchedulerBirthInputBlock (s.machine.nr 58) (s.machine.nr 58+childInputCells parents.length edges.length)
      parents.length t.machine := by
  let run := onlineStep P n m 0 T ε G false S ω
  let a := 4*bits+48
  let b := ((regs.length+1)*(4*bits+11)+4)+((12*bits+45)+(7*parents.length+26*edges.length+43))
  let u := run^[a] s
  let t := run^[b] u
  have header := schedulerReplay_prepareBirth replayPre replayPost publish erase birthPre.length childPC bits 1 floor
    n m T ε G S ω rows key parents edges rest s ready.cursor clear space
  dsimp only at header
  rw [← replayLayout] at header
  obtain ⟨status,atBirth,alive,payload,uKey,uCount,uNat,uReal,_,uBits,uFloor,_,uCursor,uKeep⟩ := header
  have headerControls : u.machine.nr 63 = s.machine.nr 63 ∧ u.machine.rr 62 = s.machine.rr 62 := by
    let i := rows.length-frameRecordCount (.create key parents edges::rest)
    obtain ⟨fuel,decodes⟩ := replayDecodedHead ready.cursor
    obtain ⟨edge,dims,row,dimensions,tag,edgeKey,_,_⟩ := (decodeEdits_frame_at decodes).2
    have more : 0 < s.machine.nr 60 := by
      rw [ready.cursor.count]
      exact (Nat.zero_le _).trans_lt (frameRecordCount_positive (.create key parents edges) rest)
    have stride : s.machine.nr 12 = 2*2^s.machine.nr 2 := by rw [ready.cursor.stride,ready.cursor.width]
    have zero : s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) edge.u) = 0 := by
      rwa [ready.cursor.width,ready.cursor.offset,edgeKey]
    have executed := schedulerReplay_birthHeader_online replayPre replayPost publish erase birthPre.length
      childPC i n m T ε G S ω s ready.cursor.pc ready.cursor.live ready.cursor.running more ready.cursor.cursor
      stride (by rwa [ready.cursor.buffer]) tag (by rwa [ready.cursor.buffer])
    dsimp only at executed
    rw [← replayLayout,zero,if_pos rfl,ready.cursor.width] at executed
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,keeps⟩ := executed
    have elapsed : 4*bits+18+2+28 = a := by dsimp [a]
    rw [elapsed] at keeps
    refine ⟨keeps 63 (by decide),?_⟩
    let code := fun base => (schedulerFrameReplayCode base publish erase birthPre.length).map OnlineInstruction.core
    have frame := schedulerPadded_calibration (code := code)
      (n := n) (m := m) (T := T) (ε := ε) (G := G) (S := S) (ω := ω) (ticks := a)
      replayLayout (by
        intro inst member
        obtain ⟨op,found,rfl⟩ := List.mem_map.mp member
        exact ⟨op,rfl,schedulerReplay_calibration_instruction _ _ _ _ op found⟩)
      ready.cursor.running (by
        intro padding length
        have padded := schedulerReplay_birthHeader_online padding [] publish erase birthPre.length
          childPC i n m T ε G S ω s (ready.cursor.pc.trans length.symm) ready.cursor.live ready.cursor.running
          more ready.cursor.cursor stride (by rwa [ready.cursor.buffer]) tag (by rwa [ready.cursor.buffer])
        dsimp only at padded
        rw [zero,if_pos rfl,ready.cursor.width,elapsed] at padded
        simpa only [List.append_nil] using And.intro padded.1 padded.2.2.1)
    exact frame.samplerStrength
  obtain ⟨uTag,uStrength⟩ := headerControls
  have uNext := uKeep 59 (by decide)
  have uArena := uKeep 58 (by decide)
  change u.machine.nr 58 = s.machine.nr 58 at uArena
  have registry := ready.pieces.ledger.unchanged uNat uReal (uBits.trans ready.cursor.width.symm)
    (uFloor.trans ready.cursor.offset.symm) uNext
  have vacant : ∀ i, ready.pieces.rows (s.machine.nr 59) i = none := by
    apply ready.pieces.inactive
    intro q member equal
    have := (ready.pieces.allocated q member).2
    omega
  have mounted := schedulerBirth_registered birthPre birthPost entry n m T regs ε G S ω u parents edges
    ready.pieces.rows ready.pieces.nodes atBirth alive ((congrArg InteractionState.done status).trans ready.cursor.running)
    payload (by rwa [uNext]) (by rwa [uNext,uBits]) (by rwa [uNext]) registry
    (by rwa [uNat,uFloor,uBits,uNext]) (by rwa [uReal,uFloor,uBits,uNext]) support usesStrength
    (by rwa [uKeep 38 (by decide),uBits,uFloor]) (by rwa [uKeep 41 (by decide),uBits])
    (by rwa [uNat,uArena])
  dsimp only at mounted
  rw [← birthLayout,uBits] at mounted
  obtain ⟨mountedState,pc,live,fresh,inputs,log,logCursor,slot,width,next,height,cursor,arena,labels,arrayRoom,arrayBase,
    ledger,keep,directory,marks,banks,low,strengthAfter,inputBlock⟩ := mounted
  have offset := keep 56 (by decide)
  have keepBanks (ctx : ℕ) (hc : ctx < 2^bits) (hp : 0 < ctx) (ne : ctx ≠ s.machine.nr 59) (i : ℕ) :
      contextBankView t.machine.nm floor bits ctx i = contextBankView s.machine.nm floor bits ctx i ∧
      contextBankView t.machine.rm floor bits ctx i = contextBankView s.machine.rm floor bits ctx i := by
    have preserved := banks ctx hc hp (by rwa [uNext]) i
    change contextBankView t.machine.nm (u.machine.nr 56) bits ctx i = contextBankView u.machine.nm (u.machine.nr 56) bits ctx i ∧
      contextBankView t.machine.rm (u.machine.nr 56) bits ctx i = contextBankView u.machine.rm (u.machine.nr 56) bits ctx i at preserved
    rw [uFloor,uNat,uReal] at preserved
    exact preserved
  have split : run^[a+b] s = t := by rw [Nat.add_comm a b,Function.iterate_add_apply]
  have fullState : t = {s with machine := t.machine,work := s.work+(a+b)} := by
    rw [Nat.add_comm a b]
    exact administrative_work status mountedState
  dsimp only
  rw [show (onlineStep P n m 0 T ε G false S ω)^[4*bits+48+
    ((regs.length+1)*(4*bits+11)+4+(12*bits+45+(7*parents.length+26*edges.length+43)))] s = t from split]
  refine ⟨fullState,pc,live,?_,?_,log,logCursor,slot.trans uNext,
    width,by rwa [uNext] at next,height,cursor.trans uCursor,(keep 60 (by decide)).trans uCount,
    by rwa [uArena] at arena,labels,by rwa [uFloor] at arrayRoom,by rwa [uArena] at arrayBase,
    ?_,?_,?_,?_,keepBanks,?_,?_,strengthAfter.trans uStrength,?_⟩
  · rwa [strengthAtHeader] at fresh
  · rwa [uReal,uKeep 57 (by decide)] at inputs
  · rwa [uNext] at ledger
  · intro j allowed
    have included : ([38,41,56,57,61,63] : List ℕ).Sublist [38,41,56,57,60,61,63] := by decide
    have mountedKeeps : t.machine.nr j = u.machine.nr j := keep j (included.subset allowed)
    refine mountedKeeps.trans ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
    · exact uKeep 38 (by decide)
    · exact uKeep 41 (by decide)
    · exact uFloor.trans ready.cursor.offset.symm
    · exact uKeep 57 (by decide)
    · exact uKeep 61 (by decide)
    · exact uTag
  · intro k
    have old : (fun i => u.machine.nm (pieceContextAddress u.machine i)) = ready.pieces.slot := by
      funext i
      have mem : u.machine.nm = s.machine.nm := uNat
      have bitsAtHeader : u.machine.nr 2 = bits := uBits
      have floorAtHeader : u.machine.nr 56 = floor := uFloor
      unfold pieceContextAddress pieceDirectoryAddress
      rw [mem,bitsAtHeader,floorAtHeader]
      simpa only [pieceContextAddress,pieceDirectoryAddress,ready.cursor.width,ready.cursor.offset] using ready.pieces.directory i
    have address : pieceContextAddress t.machine k = pieceContextAddress u.machine k := by
      have mountedWidth : t.machine.nr 2 = bits := width
      have mountedFloor : t.machine.nr 56 = u.machine.nr 56 := offset
      unfold pieceContextAddress pieceDirectoryAddress
      rw [mountedWidth,mountedFloor,uBits]
    rw [address,directory,old,uKey,uNext]
  · intro k
    have marked := marks k
    change t.machine.nm (frameRemovalAddress bits (u.machine.nr 56) k) = _ at marked
    rw [uFloor,uNat] at marked
    exact marked
  · intro i hi
    have preserved := low i (by rwa [uArena])
    change t.machine.nm i = u.machine.nm i ∧ t.machine.rm i = u.machine.rm i at preserved
    rwa [uNat,uReal] at preserved
  · refine ⟨fullState,by rwa [slot,uNext],width,offset.trans uFloor,
      ((keep 61 (by decide)).trans (uKeep 61 (by decide))).trans rootStride,
      funext fun i => (keepBanks 1 rootFits (by decide) (by omega) i).1,
      funext fun i => (keepBanks 1 rootFits (by decide) (by omega) i).2,?_,(keep 60 (by decide)).trans uCount,
      cursor.trans uCursor⟩
    intro k
    have marked := marks k
    change t.machine.nm (frameRemovalAddress bits (u.machine.nr 56) k) = _ at marked
    rw [uFloor,uNat] at marked
    exact marked
  · change SchedulerBirthInputBlock (u.machine.nr 58) (u.machine.nr 58+childInputCells parents.length edges.length)
      parents.length t.machine at inputBlock
    rwa [uArena] at inputBlock

private theorem schedulerReplay_mountErase (P replayPre replayPost erasePre erasePost resumePre resumePost : OnlineProgram)
    (before after : List ℕ) (target publish birth childPC bits floor n m T : ℕ) (regs : List (Bool × ℕ))
    (ε η : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (scan : FrameScanState)
    (batch : PieceBatch) (id : ℕ) (rest : List PieceEdit) (s : InteractionState)
    (replayLayout : P = replayPre ++ (schedulerFrameReplayCode replayPre.length publish erasePre.length birth).map .core ++ replayPost)
    (eraseLayout : P = erasePre ++ schedulerEraseCode erasePre.length resumePre.length regs ++ erasePost)
    (resumeLayout : P = resumePre ++ (resumeDispatchCode resumePre.length (before++target::after)).map .core ++ resumePost)
    (ordered : ∀ address ∈ before, address < target)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge batch.start.key id::rest) s)
    (member : batch ∈ scan.batches)
    (clear : s.machine.nm (frameRemovalAddress bits floor batch.start.key) = 0)
    (support : RegistersSupported regs (activeChildState ((onlineStep P n m 0 T ε G false S ω)^[4*bits+38] s).machine 0))
    (buffers : ArithmeticState) (bufferIdentity : buffers = ready.pieces.buffers batch.start.key)
    {old : EncodedUpdate} (input : ChildInputArrays buffers batch.start.parent.length batch.start.live.length η batch.start.live old)
    (continuation : buffers.nr 54 = target)
    (separate : buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19)
    (room : buffers.nr 19+2 ≤ floor) (safe : 3*s.machine.nm 0 < buffers.nr 19)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) :
    let child := (ready.pieces.paused batch.start.key).machine
    let ctx := ready.pieces.slot batch.start.key
    let ticks := 4*bits+38+((2*before.length+3)+((4*bits+13)+(6+
      ((24+regs.length*(4*bits+11))+(4*bits+13)))))
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = target ∧ t.machine.halted = false ∧
    activeChildState t.machine child.pc = child ∧
    ChildInputArrays t.machine batch.start.parent.length batch.start.live.length η batch.start.live ([1,id],[]) ∧
    ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧ t.machine.nr 37 = child.nm 0 ∧ t.machine.nr 1 = ctx ∧
    t.machine.nr 2 = bits ∧ t.machine.nr 19 = buffers.nr 19 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    t.machine.nr 60 = frameRecordCount rest ∧
    SchedulerLedgerContents t.machine ready.pieces.rows ready.pieces.nodes ∧
    (∀ j, j ∈ ([38,41,56,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ i, i < buffers.nr 19 ∨ buffers.nr 19+2 ≤ i → t.machine.nm i = s.machine.nm i) ∧ t.machine.rm = s.machine.rm ∧
    SchedulerMountedEdit bits floor rows rest s t ticks ∧
    let deliveryTicks := ((4*bits+13)+(6+((24+regs.length*(4*bits+11))+(4*bits+13))))+(4*bits+38)
    let delivery := (onlineStep P n m 0 T ε G false S ω)^[deliveryTicks] s
    (delivery.machine.pc = resumePre.length ∧ delivery.done = false ∧ delivery.machine.halted = false ∧
      delivery.machine.nr 1 = ctx ∧ delivery.history.2.2 = s.history.2.2 ∧
      ChildInputArrays delivery.machine batch.start.parent.length batch.start.live.length η batch.start.live ([1,id],[])) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    (∀ j, 17 ≤ j → j ≤ 22 → t.machine.nr j = buffers.nr j) ∧
    SchedulerEraseMountTrace P bits regs.length erasePre.length
      (erasePre.length+(schedulerEraseCode erasePre.length resumePre.length regs).length)
      resumePre.length n m T ticks ctx ε G S ω s := by
  let run := onlineStep P n m 0 T ε G false S ω
  let a := 4*bits+38
  let b := (2*before.length+3)+((4*bits+13)+(6+((24+regs.length*(4*bits+11))+(4*bits+13))))
  let u := run^[a] s
  let t := run^[b] u
  let ctx := ready.pieces.slot batch.start.key
  let child := (ready.pieces.paused batch.start.key).machine
  have read := schedulerReplay_prepareErase replayPre replayPost publish erasePre.length birth childPC bits 1 floor
    n m T ε G S ω rows batch.start.key id rest s ready.cursor clear
  dsimp only at read
  rw [← replayLayout] at read
  obtain ⟨status,atErase,alive,keyAt,idAt,count,cursor,nat,real,keep⟩ := read
  have width : u.machine.nr 2 = s.machine.nr 2 := keep 2 (by decide)
  have offset : u.machine.nr 56 = s.machine.nr 56 := keep 56 (by decide)
  have uKey : u.machine.nr 27 = batch.start.key := keyAt
  have uNat : u.machine.nm = s.machine.nm := nat
  have uReal : u.machine.rm = s.machine.rm := real
  have selected := ready.pieces.allocated batch member
  have headerControls : u.machine.nr 63 = s.machine.nr 63 ∧ u.machine.rr 62 = s.machine.rr 62 := by
    let i := rows.length-frameRecordCount (.eraseEdge batch.start.key id::rest)
    obtain ⟨fuel,decodes⟩ := replayDecodedHead ready.cursor
    obtain ⟨edge,row,tag,edgeKey,_⟩ := (decodeEdits_frame_at decodes).2
    have more : 0 < s.machine.nr 60 := by
      rw [ready.cursor.count]
      exact (Nat.zero_le _).trans_lt (frameRecordCount_positive (.eraseEdge batch.start.key id) rest)
    have zero : s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) edge.u) = 0 := by
      rwa [ready.cursor.width,ready.cursor.offset,edgeKey]
    have result := schedulerReplay_eraseHeader_online replayPre replayPost publish erasePre.length birth childPC i n m T ε G S ω s
      ready.cursor.pc ready.cursor.live ready.cursor.running more ready.cursor.cursor (by rw [ready.cursor.stride,ready.cursor.width])
      (by rwa [ready.cursor.buffer]) tag
    dsimp only at result
    rw [← replayLayout,zero,if_pos rfl,ready.cursor.width] at result
    obtain ⟨_,_,_,_,_,_,_,_,_,control⟩ := result
    have elapsed : 4*bits+18+2+18 = a := by dsimp [a]
    rw [elapsed] at control
    refine ⟨control 63 (by decide),?_⟩
    let code := fun base => (schedulerFrameReplayCode base publish erasePre.length birth).map OnlineInstruction.core
    have frame := schedulerPadded_calibration (code := code)
      (n := n) (m := m) (T := T) (ε := ε) (G := G) (S := S) (ω := ω) (ticks := a)
      replayLayout (by
        intro inst member
        obtain ⟨op,found,rfl⟩ := List.mem_map.mp member
        exact ⟨op,rfl,schedulerReplay_calibration_instruction _ _ _ _ op found⟩)
      ready.cursor.running (by
        intro padding length
        have padded := schedulerReplay_eraseHeader_online padding [] publish erasePre.length birth childPC i
          n m T ε G S ω s (ready.cursor.pc.trans length.symm) ready.cursor.live ready.cursor.running
          more ready.cursor.cursor (by rw [ready.cursor.stride,ready.cursor.width]) (by rwa [ready.cursor.buffer]) tag
        dsimp only at padded
        rw [zero,if_pos rfl,ready.cursor.width,elapsed] at padded
        simpa only [List.append_nil] using And.intro padded.1 padded.2.2.1)
    exact frame.samplerStrength
  obtain ⟨uTag,uStrength⟩ := headerControls
  obtain ⟨bufferNat,bufferReal,bufferFloor⟩ := ready.pieces.bufferBanks batch member
  rw [← bufferIdentity] at bufferNat bufferReal bufferFloor
  have lookup : u.machine.nm (pieceContextAddress u.machine (u.machine.nr 27)) = ctx := by
    unfold pieceContextAddress pieceDirectoryAddress
    rw [uNat,width,offset,uKey]
    exact ready.pieces.directory batch.start.key
  have stored := (ready.pieces.children batch member).preserve_bank offset width
    (by rw [uNat]) (by rw [uReal])
  have metadata (j : Fin 9) : u.machine.nm (metadataHead (atContext u.machine ctx)+j.val) =
      buffers.nr (childMetadataRegisters[j.val]'j.isLt) := by
    have tag : u.machine.nr 57 = s.machine.nr 57 := keep 57 (by decide)
    have eq : metadataHead (atContext u.machine ctx) = metadataHead (atContext s.machine ctx) := by
      simp [metadataHead,atContext,tag]
    rw [uNat,eq,bufferIdentity]
    exact ready.pieces.metadata batch member j
  let code := schedulerEraseCode erasePre.length resumePre.length regs
  let pad := List.replicate erasePre.length (OnlineInstruction.core .halt)
  have padLen : pad.length = erasePre.length := List.length_replicate
  have widthAt : u.machine.nr 2 = bits := width.trans ready.cursor.width
  have eraseRun (Q beforeBlock afterBlock : OnlineProgram)
      (base : beforeBlock.length = erasePre.length)
      (layout : Q = beforeBlock ++ schedulerEraseCode beforeBlock.length resumePre.length regs ++ afterBlock) :=
    schedulerErase_resumeChild Q beforeBlock afterBlock resumePre resumePost before after target n m T
      batch.start.parent.length batch.start.live.length regs ε η G batch.start.live S ω u child
      layout (atErase.trans base.symm) alive ((congrArg InteractionState.done status).trans ready.cursor.running)
      ctx lookup ⟨by omega,by rw [width]; exact selected.2.trans_le ready.pieces.nextFits⟩ stored support buffers input metadata
      continuation (bufferFloor.trans offset.symm) (bufferNat.trans nat.symm) (bufferReal.trans real.symm) separate
      (by rw [bufferFloor,ready.cursor.offset]; exact room)
      (by rwa [keep 38 (by decide),width,offset,ready.cursor.width,ready.cursor.offset])
      (by rwa [keep 41 (by decide),width,ready.cursor.width])
  have actual := eraseRun P erasePre erasePost rfl eraseLayout
  dsimp only at actual
  rw [widthAt] at actual
  obtain ⟨delivery,resume⟩ := actual
  obtain ⟨changed,pc,live,view,arrays,log,logCursor,height,slot,tWidth,buffer,tKeep,tNat,tReal,tStrength,bases⟩ :=
    resume resumeLayout ordered
  let h := schedulerEraseHandlerTicks bits regs.length
  let arrived := run^[h] u
  have guardedRun := eraseRun (bernsteinGuardedBlock erasePre.length code) pad [] padLen
    (by simp only [bernsteinGuardedBlock,padLen,List.append_nil]; rfl)
  dsimp only at guardedRun
  rw [widthAt] at guardedRun
  have window := bernsteinGuardedBlock_transfer erasePre code erasePost n m T ε G S ω u h
    guardedRun.1.2.1 guardedRun.1.2.2.1
  have handlerWindow (i : ℕ) (hi : i < h) :
      erasePre.length ≤ (run^[i] u).machine.pc ∧
      (run^[i] u).machine.pc < erasePre.length+code.length := by
    have shape : erasePre++code++erasePost = P := eraseLayout.symm
    simpa only [shape] using window.2 i hi
  have dispatch := bernsteinResumeDispatch_control (n := n) (m := m) (T := T) (ε := ε) (G := G) (S := S)
    (ω := ω) (s := arrived) resumeLayout
    delivery.1 delivery.2.2.1 delivery.2.1 delivery.2.2.2.2.2.2 ordered
  have dispatchSlot := schedulerResumeDispatch_window_slot resumeLayout dispatch.2
  have trace : SchedulerEraseMountTrace P bits regs.length erasePre.length (erasePre.length+code.length)
      resumePre.length n m T (a+b) ctx ε G S ω s := by
    have splitMount : run^[a+b] s = t := by rw [Nat.add_comm a b,Function.iterate_add_apply]
    refine ⟨?_,?_,?_,?_⟩
    · change h+a ≤ a+(2*before.length+3+h)
      omega
    · change (run^[a+b] s).history.2.2 = s.history.2.2
      rw [splitMount]
      have fromMount := congrArg (fun z : InteractionState => z.history.2.2) changed
      have fromHeader := congrArg (fun z : InteractionState => z.history.2.2) status
      exact fromMount.trans fromHeader
    · intro i low high
      have shifted : run^[i] s = run^[i-a] u := by
        conv_lhs => rw [show i = (i-a)+a by omega,Function.iterate_add_apply]
      change erasePre.length ≤ (run^[i] s).machine.pc ∧ _
      rw [shifted]
      exact handlerWindow (i-a) (by change i < h+a at high; omega)
    · intro i low high
      have shifted : run^[i] s = run^[i-(h+a)] arrived := by
        conv_lhs => rw [show i = (i-(h+a))+h+a by change h+a ≤ i at low; omega,
          Function.iterate_add_apply,Function.iterate_add_apply]
      have bound : i-(h+a) < 2*before.length+3 := by
        change h+a ≤ i at low
        change i < a+(2*before.length+3+h) at high
        omega
      change resumePre.length ≤ (run^[i] s).machine.pc ∧ (run^[i] s).machine.nr 1 = ctx
      rw [shifted]
      exact ⟨(dispatch.2 _ bound).1,(dispatchSlot _ bound.le).trans delivery.2.2.2.1⟩
  have tOffset := (tKeep 56 (by decide)).trans offset
  have tNext := (tKeep 59 (by decide)).trans (keep 59 (by decide))
  have safeNat (i : ℕ) (hi : i < buffers.nr 19 ∨ buffers.nr 19+2 ≤ i) : t.machine.nm i = s.machine.nm i :=
    (tNat i hi).trans (congrFun nat i)
  have sameReal : t.machine.rm = s.machine.rm := tReal.trans real
  have sameOutput : readOutput t.machine = readOutput s.machine := by
    simp only [readOutput,safeNat 0 (Or.inl (by omega)),sameReal]
    apply List.map_congr_left
    intro i inside
    have bound := List.mem_range.mp inside
    rw [safeNat (3*i+1) (Or.inl (by omega)),safeNat (3*i+2) (Or.inl (by omega)),safeNat (3*i+3) (Or.inl (by omega))]
  have high i (above : floor ≤ i) : t.machine.nm i = s.machine.nm i := safeNat i (Or.inr (room.trans above))
  have sameLedger := ready.pieces.ledger.preserve_coordinator (tWidth.trans ready.cursor.width.symm) tOffset tNext sameOutput
    (fun i _ => by
      unfold contextBankView
      exact high _ (by rw [ready.cursor.offset]; exact mountedEdit_ledger_address_outside_io (by omega)))
  have split : run^[a+b] s = t := by rw [Nat.add_comm a b,Function.iterate_add_apply]
  have full : t = {s with machine := t.machine,work := s.work+(a+b)} := by
    rw [Nat.add_comm a b]
    exact administrative_work status changed
  dsimp only
  rw [show (onlineStep P n m 0 T ε G false S ω)^[4*bits+38+((2*before.length+3)+
    ((4*bits+13)+(6+((24+regs.length*(4*bits+11))+(4*bits+13)))))] s = t from split]
  refine ⟨full,pc,live,view,by rwa [idAt] at arrays,log,logCursor,by simpa [readOutput] using height,
    slot,tWidth,buffer,(tKeep 28 (by decide)).trans cursor,(tKeep 60 (by decide)).trans count,sameLedger,?_,
    safeNat,sameReal,?_,?_⟩
  · intro j allowed
    have included : ([38,41,56,57,58,59,61,63] : List ℕ).Sublist [28,38,41,56,57,58,59,60,61,63] := by decide
    apply (tKeep j (included.subset allowed)).trans
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact keep 38 (by decide)
    · exact keep 41 (by decide)
    · exact keep 56 (by decide)
    · exact keep 57 (by decide)
    · exact keep 58 (by decide)
    · exact keep 59 (by decide)
    · exact keep 61 (by decide)
    · exact uTag
  · refine ⟨full,by rw [slot]; exact selected.1,tWidth,tOffset.trans ready.cursor.offset,
      ((tKeep 61 (by decide)).trans (keep 61 (by decide))).trans rootStride,?_,by rw [sameReal],?_,
      (tKeep 60 (by decide)).trans count,(tKeep 28 (by decide)).trans cursor⟩
    · funext i
      apply high
      have base : floor ≤ contextAddress bits 0 (floor+i) := mountedEdit_ledger_address_outside_io (by omega)
      simp only [contextBankView,contextAddress] at base ⊢
      omega
    · intro k
      unfold frameRemovalAddress
      exact high _ (mountedEdit_ledger_address_outside_io (by omega))
  · refine ⟨?_,tStrength.trans uStrength,bases,trace⟩
    rw [Function.iterate_add_apply]
    obtain ⟨position,active,running,selected,inputs,draws,_⟩ := delivery
    have same := congrArg (fun z : InteractionState => z.history.2.2) status
    exact ⟨position,active,running,selected,draws.trans same,by rwa [idAt] at inputs⟩

private theorem SchedulerPrivateVisit.count
    {P : OnlineProgram} {slots decomposition piece n m T mounted callback lo hi slot ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState} {tapes full : Fin (slots+1) → BucketTape}
    (yields seen : Fin (slots+1) → ℕ) (stream : unreadActivationTapes full seen = tapes)
    (visit : SchedulerPrivateVisit (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,tapes)).1)
      mounted callback lo hi slot ticks)
    (rootOutside : decomposition < lo ∨ hi ≤ decomposition) (pieceOutside : piece < lo ∨ hi ≤ piece)
    (callbackAt : callback = decomposition ∨ callback = piece) (fits : slot < slots+1) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun q => schedulerActiveSlot slots q.1)
      (monitorScheduler slots decomposition piece advance) full
    let selected : Fin (slots+1) := ⟨slot,fits⟩
    let before := (monitor^[mounted] ((s,yields),seen)).1.2
    (monitor^[visit.index+1] ((s,yields),seen)).1.2 = Function.update before selected (before selected+1) := by
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let routed := bernsteinRoutedStep slots P n m T ε G S
  let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun q => schedulerActiveSlot slots q.1)
    (monitorScheduler slots decomposition piece advance) full
  let p := monitor^[mounted] ((s,yields),seen)
  let selected : Fin (slots+1) := ⟨slot,fits⟩
  let relative := visit.index-mounted
  have base : routed^[mounted] (s,tapes) = (p.1.1,unreadActivationTapes full p.2) := by
    rw [← stream]
    have visible := routedReadRun_tape_view (schedulerDrawStates P) advance
      (schedulerActiveSlot slots) full s seen mounted
    have physical := schedulerMonitor_physical slots decomposition piece P n m T ε G S full s yields seen mounted
    dsimp only at visible physical
    rw [← physical] at visible
    exact visible
  have atTick (i : ℕ) : (routed^[i] (p.1.1,unreadActivationTapes full p.2)).1 =
      (routed^[i+mounted] (s,tapes)).1 := by
    rw [Function.iterate_add_apply,base]
  have exactTime : relative+mounted = visit.index := by
    have bound := visit.afterMount
    dsimp [relative]
    omega
  have measured := schedulerMonitor_compiled_yield slots decomposition piece P n m T ε G S full p.1.1 p.1.2 p.2
    relative lo hi selected rootOutside pieceOutside
  dsimp only at measured ⊢
  have count := measured (by
      intro i within
      change lo ≤ (routed^[i] (p.1.1,unreadActivationTapes full p.2)).1.machine.pc ∧
        (routed^[i] (p.1.1,unreadActivationTapes full p.2)).1.machine.pc < hi
      rw [atTick]
      exact visit.nativeWindow (i+mounted) (by omega) (by omega))
    (by
      let u := (routed^[relative] (p.1.1,unreadActivationTapes full p.2)).1
      change u.machine.pc = decomposition ∨ u.machine.pc = piece
      have port : u.machine.pc = callback := by
        change (routed^[relative] (p.1.1,unreadActivationTapes full p.2)).1.machine.pc = _
        rw [atTick,exactTime]
        exact visit.callbackPC
      rwa [port])
    (by
      change schedulerActiveSlot slots (routed^[relative] (p.1.1,unreadActivationTapes full p.2)).1 = selected
      rw [atTick,exactTime]
      have active : (routed^[visit.index] (s,tapes)).1.machine.nr 1 = slot := visit.callbackSlot
      simp [schedulerActiveSlot,active,selected,show slot ≤ slots by omega])
  change (monitor^[relative+1] p).1.2 = _ at count
  have steps : relative+1+mounted = visit.index+1 := by omega
  rw [show visit.index+1 = relative+1+mounted from steps.symm,Function.iterate_add_apply]
  exact count

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

theorem solution :
  scheduler_mounted_edit_proposition_1 ∧
  scheduler_mounted_edit_proposition_2 ∧
  scheduler_mounted_edit_proposition_3 ∧
  scheduler_mounted_edit_proposition_4 ∧
  scheduler_mounted_edit_proposition_5 ∧
  scheduler_mounted_edit_proposition_6 ∧
  scheduler_mounted_edit_proposition_7 ∧
  scheduler_mounted_edit_proposition_8 ∧
  scheduler_mounted_edit_proposition_9 ∧
  scheduler_mounted_edit_proposition_10 ∧
  scheduler_mounted_edit_proposition_11 ∧
  scheduler_mounted_edit_proposition_12 :=
  ⟨@frameRemovalAddress_ne_directory,
   @frameRemovalAddress_separate,
   @schedulerResume_online,
   @schedulerMount_online,
   @schedulerDeletionInput_online,
   @bernsteinResumeDispatch_control,
   @SchedulerEraseMountTrace.routed,
   @schedulerMonitor_compiled_yield,
   @schedulerErase_resumeChild,
   @schedulerReplay_live_unmarked,
   @schedulerReplay_mountBirth,
   @schedulerReplay_mountErase⟩

#print axioms solution
