-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_reconcile_logged_row_step
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T16:08:31.214485+00:00
-- url     : https://prove2.me/submissions/f0d1ef52-64b2-4593-96d3-10d7d08354f7

import Definitions.hex_a3.hex_4c.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedCommitPrefix
import Theorems.hex_30.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_boundaries_specifications
import Theorems.hex_7a.hex_a9.Thm_AdaptiveRefresh_Main_Reduction_scheduler_installed_runs_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_f5.hex_59.Thm_AdaptiveRefresh_Main_Reduction_scheduler_replay_frame_batch_specifications
import Theorems.hex_7e.hex_ec.Thm_AdaptiveRefresh_Main_Reduction_scheduler_program_entry_specifications
import Theorems.hex_6c.hex_ac.Thm_AdaptiveRefresh_Main_Reduction_scheduler_indexed_reconciliation_specifications
import Theorems.hex_e2.hex_cc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_reconciliation_scan_specifications
import Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_20.hex_a8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_output_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_fa.hex_60.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_install_specifications
import Theorems.hex_74.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_store_log_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_ae.hex_65.Thm_AdaptiveRefresh_Main_Reduction_scheduler_online_block_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private readIndexedRow from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private ledgerEraseRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
open private ledgerInsertRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
open private encodeLoggedStore from Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog
open private naturalDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts

set_option linter.defProp false in
private abbrev scheduler_initial_replay_entry_specifications := @scheduler_dense_boundaries_specifications.1

set_option linter.defProp false in
private abbrev schedulerRun_window_past_entry := @scheduler_initial_replay_entry_specifications.2.2.1

set_option linter.defProp false in
private abbrev scheduler_installed_control_specifications := @scheduler_installed_runs_specifications.1

set_option linter.defProp false in
private abbrev scheduler_native_activation_specifications := @scheduler_installed_runs_specifications.2.1

set_option linter.defProp false in
private abbrev bernsteinCallback_strength := @scheduler_installed_control_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinNative_strength := @scheduler_installed_control_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerCounter_of_no_draw := @scheduler_native_activation_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_routed_activation := @scheduler_native_activation_specifications.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_quiet_control_specifications := @scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.no_draw := @scheduler_quiet_control_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinGuardedBlock_quiet := @scheduler_quiet_control_specifications.2.1

set_option linter.defProp false in
private abbrev scheduler_ledger_row_append_specifications := @scheduler_replay_frame_batch_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_ledger_row_erase_specifications := @scheduler_replay_frame_batch_specifications.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.append_physical := @scheduler_ledger_row_append_specifications.2

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.erase_physical := @scheduler_ledger_row_erase_specifications.2

set_option linter.defProp false in
private abbrev LedgerNode.mountedEdit_above := @scheduler_ledger_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev LedgerNode.mountedEdit_ne_link := @scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev LedgerNode.mountedEdit_owner_ne_link := @scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev PackedLedgerFrame.append := @scheduler_ledger_invariant_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev PackedLedgerFrame.erase := @scheduler_ledger_invariant_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev PackedLedgerFrame.trans := @scheduler_ledger_invariant_specifications.2.1

set_option linter.defProp false in
private abbrev PackedLedgerFrame.unchanged := @scheduler_ledger_invariant_specifications.1

set_option linter.defProp false in
private abbrev PackedLedgerFrame.weaken := @scheduler_ledger_invariant_specifications.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.after_child := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.append_ready := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.count_le := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.erase_ready := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.preserve_coordinator := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.unchanged := @scheduler_ledger_invariant_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev appendLedgerOutput_controls := @scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev appendLedgerOutput_positions := @scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev appendLedgerOutput_readOutput := @scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev appendLedgerOutput_relocate := @scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.1

set_option linter.defProp false in
private abbrev eraseLedgerOutput_controls := @scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev eraseLedgerOutput_positions := @scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev eraseLedgerOutput_relocate := @scheduler_ledger_output_specifications.{0, 0, 0}.2.2.2.2.1

set_option linter.defProp false in
private abbrev reconcileIndexedRow_afterErase := @scheduler_indexed_reconciliation_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev reconcileIndexedRow_afterProject := @scheduler_indexed_reconciliation_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev reconcileIndexedRow_length := @scheduler_indexed_reconciliation_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev reconcileIndexedRow_lookup := @scheduler_indexed_reconciliation_specifications.2.1

set_option linter.defProp false in
private abbrev reconcileIndexedRow_project := @scheduler_indexed_reconciliation_specifications.2.2.1

set_option linter.defProp false in
private abbrev reconcileIndexedRow_select := @scheduler_indexed_reconciliation_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev replay_projected_rows_filtered := @scheduler_indexed_reconciliation_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReconcileCode_length := @scheduler_indexed_reconciliation_specifications.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev schedulerReconcile_begin := @scheduler_reconciliation_scan_specifications.2.1

set_option linter.defProp false in
private abbrev schedulerReconcile_continue := @scheduler_reconciliation_scan_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReconcile_finish := @scheduler_reconciliation_scan_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReconcile_scanHeight := @scheduler_reconciliation_scan_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReconcile_scanLog := @scheduler_reconciliation_scan_specifications.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev schedulerReconcile_setup := @scheduler_reconciliation_scan_specifications.1

set_option linter.defProp false in
private abbrev StoredChild.preserve_bank := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev StoredChild.readOutput := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerParkCode_length := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerPark_correct := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev ChildLogSegment.preserve := @scheduler_store_log_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev ChildStoreTrace.retarget := @scheduler_store_log_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev ledgerLogAddress_add := @scheduler_store_log_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev mountedEdit_relocateBranch_liveRun := @instruction_block_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerAbsoluteCore_run := @scheduler_online_block_specifications.1

set_option linter.defProp false in
private abbrev schedulerRouted_of_no_draw := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinGuardedBlock_transfer := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein_no_draw_prefix := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev onlineRun_same_outputs_graph := @scheduler_yield_guard_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev pausedYield_visible_frame := @scheduler_yield_guard_specifications.2.2.1

set_option linter.defProp false in
private abbrev deliver_empty_message := @scheduler_yield_guard_specifications.1

set_option linter.defProp false in
private abbrev schedulerCallback_targets_after_entry := @scheduler_program_entry_specifications.2.1

set_option linter.defProp false in
private abbrev arithmeticRun_preserves_register := @scheduler_birth_install_specifications.1

private theorem reconcile_block_fetch (pre post : List ArithmeticInstruction) (next : ℕ) {i : ℕ}
    (inside : i < 213) :
    (pre ++ reconcileIndexedRowCode pre.length next ++ post)[pre.length+i]? =
      (reconcileIndexedRowCode pre.length next)[i]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rwa [reconcileIndexedRow_length])]

/-- Execute the already-selected erase part of the row handler. -/
private theorem reconcileIndexedRow_erase (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+33) (live : s.halted = false)
    (position : ℕ) (ready : SchedulerEraseRow s position) :
    let f := arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post)
    let t := f^[8*s.nr 2+71] s
    let p := s.nr 44
    let d := s.nr 41
    let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
    let tail := s.nm (owner (s.nm 0))
    let nextNode := s.nm (p+d)
    let prev := s.nm (p+d+d)
    let positions := Function.update (Function.update (Function.update s.nm (owner (position+1)) tail)
      tail (position+1)) p 0
    let writes := Function.update (Function.update positions (prev+d) nextNode) (nextNode+d+d) prev
    t.pc = pre.length+110 ∧ t.halted = false ∧ t.nm 0 = s.nm 0-1 ∧
    (∀ i < t.nm 0, (readOutput t)[i]? = (readOutput s)[if i = position then s.nm 0-1 else i]?) ∧
    (∀ i, 3*s.nm 0 < i → t.nm i = writes i ∧ t.rm i = s.rm i) ∧
    LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) owner t ∧
    (∀ j, j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] : List ℕ) → t.nr j = s.nr j) := by
  let block := reconcileIndexedRowCode pre.length next
  let front := pre ++ block.take 33
  let tail := block.drop 110 ++ post
  let u := {s with pc := 0}
  let ticks := 8*s.nr 2+71
  have frontLen : front.length = pre.length+33 := by simp [front,block,reconcileIndexedRow_length]
  have shape : pre ++ block ++ post = front ++ eraseLedgerOutputCode front.length ++ tail := by
    rw [frontLen]
    simp only [front,tail,List.append_assoc]
    rfl
  obtain ⟨target,alive,count,rows,banks,table⟩ := eraseLedgerOutput_positions u rfl live position
    ready.indexed ready.inside ready.room ready.stride ready.node ready.last ready.next ready.prev ready.positions
  have entered : shiftPC front.length u = s := by
    change {s with pc := front.length+0} = s
    rw [Nat.add_zero,frontLen,← pc] <;> cases s <;> rfl
  have execution := mountedEdit_relocateBranch_liveRun front (eraseLedgerOutputCode 0) tail u ticks alive
  rw [eraseLedgerOutput_relocate,← shape,entered] at execution
  dsimp only
  rw [show (arithmeticStep (pre ++ block ++ post))^[ticks] s = _ from execution]
  refine ⟨?_,alive,count,rows,banks,table,fun j safe => eraseLedgerOutput_controls u ticks j safe⟩
  change front.length+_ = pre.length+110
  rw [frontLen,target]

private theorem reconcileIndexedRow_loadProjected (pre post : List ArithmeticInstruction) (next childPC : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+112) (live : s.halted = false)
    (stride : s.nr 61 = 2*2^s.nr 2) (row : s.nr 34 < (readOutput (activeChildState s childPC)).length)
    (parents : List ℕ) (a : ChildArray s.nm (s.nr 19+4) parents.length parents)
    (hu : ((readOutput (activeChildState s childPC))[s.nr 34]'row).u < parents.length)
    (hv : ((readOutput (activeChildState s childPC))[s.nr 34]'row).v < parents.length) :
    let t := (arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post))^[8*s.nr 2+42] s
    let edge := (readOutput (activeChildState s childPC))[s.nr 34]'row
    cachedRow t = {edge with u := parents[edge.u]'hu,v := parents[edge.v]'hv} ∧
    t.pc = pre.length+160 ∧ t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 16 ≤ j → t.nr j = s.nr j) := by
  let block := reconcileIndexedRowCode pre.length next
  let front := pre ++ block.take 112
  let tail := block.drop 160 ++ post
  have frontLen : front.length = pre.length+112 := by simp [front,block,reconcileIndexedRow_length]
  have shape : pre ++ block ++ post = front ++ readIndexedRow front.length ++ projectCachedRowCode ++ tail := by
    rw [frontLen]
    simp only [front,tail,List.append_assoc]
    rfl
  have read := reconcileIndexedRow_project front tail s childPC (pc.trans frontLen.symm) live stride row parents a hu hv
  dsimp only at read ⊢
  rw [← shape,frontLen] at read
  simpa only [Nat.add_assoc] using read

/-- Append one projected row and take the common jump out of the
replacement block. The graph and ledger effects are the packed
append's existing contract. -/
private theorem reconcileIndexedRow_append (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+162) (live : s.halted = false)
    (room : 3*(s.nm 0+1) < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2)
    (node : LedgerNode (s.nr 2) (s.nr 56) (s.nr 44))
    (head : LedgerNode (s.nr 2) (s.nr 56) (s.nr 45))
    (neighbor : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 45+s.nr 41)))
    (fresh : s.nm (s.nr 44) = 0)
    (table : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) s) :
    let f := arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post)
    let t := f^[4*s.nr 2+48] s
    let p := s.nr 44
    let h := s.nr 45
    let d := s.nr 41
    let neighbor := s.nm (h+d)
    let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
    let indexed := Function.update (Function.update s.nm p (s.nm 0+1)) (owner (s.nm 0+1)) p
    let linked := Function.update (Function.update (Function.update (Function.update
      indexed (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
    t.pc = next ∧ t.halted = false ∧ readOutput t = readOutput s ++ [cachedRow s] ∧
    (∀ a, 3*(s.nm 0+1) < a → t.nm a = linked a ∧ t.rm a = s.rm a) ∧
    LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) owner t ∧
    (∀ j, j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] : List ℕ) → t.nr j = s.nr j) := by
  let block := reconcileIndexedRowCode pre.length next
  let front := pre ++ block.take 162
  let tail := [.jump next] ++ post
  let u := {s with pc := 0}
  let ticks := 4*s.nr 2+47
  let f := arithmeticStep (pre ++ block ++ post)
  let q := (arithmeticStep (appendLedgerOutputCode 0))^[ticks] u
  have frontLen : front.length = pre.length+162 := by simp [front,block,reconcileIndexedRow_length]
  have shape : pre ++ block ++ post = front ++ appendLedgerOutputCode front.length ++ tail := by
    rw [frontLen]
    simp only [front,tail,List.append_assoc]
    rfl
  have headNe : s.nr 45+s.nr 41 ≠ s.nr 44 := by
    simpa [stride] using (node.mountedEdit_ne_link head (field := 1) (by decide) (by decide)).symm
  have ownerNe : s.nr 45+s.nr 41 ≠ ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0+1) := by
    simpa [stride] using (head.mountedEdit_owner_ne_link (field := 1) (s.nm 0+1)).symm
  obtain ⟨output,position,alive,banks⟩ := appendLedgerOutput_readOutput u rfl live
    room head.mountedEdit_above node.mountedEdit_above neighbor.mountedEdit_above headNe ownerNe
  have keep := appendLedgerOutput_positions u rfl live room stride node head neighbor fresh table
  have entered : shiftPC front.length u = s := by
    change {s with pc := front.length+0} = s
    rw [Nat.add_zero,frontLen,← pc] <;> cases s <;> rfl
  have execution := mountedEdit_relocateBranch_liveRun front (appendLedgerOutputCode 0) tail u ticks alive
  rw [appendLedgerOutput_relocate,← shape,entered] at execution
  have jump : f (shiftPC front.length q) = {q with pc := next} := by
    have word : (pre ++ block ++ post)[pre.length+212]? = some (.jump next) :=
      (reconcile_block_fetch pre post next (i := 212) (by decide)).trans rfl
    have liveHere : (shiftPC front.length q).halted = false := alive
    have atJump : (shiftPC front.length q).pc = pre.length+212 := by
      change front.length+q.pc = _
      rw [frontLen,show q.pc = 50 from position]
    change arithmeticStep (pre ++ block ++ post) (shiftPC front.length q) = _
    rw [arithmeticStep,if_neg (by simp [liveHere]),atJump,word] <;> rfl
  dsimp only
  change let t := f^[4*s.nr 2+48] s; _
  dsimp only
  rw [show 4*s.nr 2+48 = 1+ticks by dsimp [ticks]; omega,Function.iterate_add_apply f 1,
    Function.iterate_one,show f^[ticks] s = shiftPC front.length q from execution,jump]
  exact ⟨rfl,alive,output,banks,keep,fun j safe => appendLedgerOutput_controls u ticks j safe⟩

set_option maxHeartbeats 900000 in
/-- On entry to the replacement's read phase, the old packed position
has been cleared. All child data and the working log still agree with
the state at entry. -/
private theorem reconcileIndexedRow_clear (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (row : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ)
    (pc : s.pc = pre.length) (live : s.halted = false) (book : SchedulerLedgerContents s row nodes)
    (allocated : 2 ≤ s.nr 1 ∧ s.nr 1 < s.nr 59) (fits : s.nr 59 ≤ 2^s.nr 2)
    (stride : s.nr 41 = 8*2^s.nr 2) (room : 3*s.nm 0 < s.nr 56) :
    let f := arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post)
    let addr := ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 34+1) 0
    ∃ ticks ≤ 16*s.nr 2+98,
      let t := f^[ticks] s
      t.pc = pre.length+110 ∧ t.halted = false ∧ t.nr 44 = addr ∧ t.nm 0 ≤ s.nm 0 ∧
      SchedulerLedgerContents t (ledgerEraseRow row (s.nr 1) (s.nr 34))
        (Function.update nodes (s.nr 1) ((nodes (s.nr 1)).erase addr)) ∧
      PackedLedgerFrame s t (s.nm 0) ∧
      (∀ j, j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61] : List ℕ) →
        t.nr j = s.nr j) := by
  let f := arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post)
  let addr := ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 34+1) 0
  let a := 8*s.nr 2+26
  let u := f^[a] s
  obtain ⟨atTest,alive,pointer,position,zero,nat,real,_,kept⟩ := reconcileIndexedRow_lookup pre post next s pc live
  have keepU (j : ℕ) (safe : j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61] : List ℕ)) :
      u.nr j = s.nr j := by
    have fields : (j = 1 ∨ j = 2 ∨ 8 < j) ∧ j ≠ 44 ∧ j ≠ 46 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
      omega
    exact kept j fields.1 fields.2.1 fields.2.2
  let q := f u
  have branch := reconcileIndexedRow_select pre post next u atTest alive zero
  have qView : q = {u with pc := if s.nm addr = 0 then pre.length+110 else pre.length+33} := by
    rw [show q = _ from branch,show u.nr 46 = s.nm addr from position]
  have keepQ (j : ℕ) : q.nr j = u.nr j := by rw [qView]
  have qNat : q.nm = s.nm := by rw [qView]; exact nat
  have qReal : q.rm = s.rm := by rw [qView]; exact real
  have qAlive : q.halted = false := by rw [qView]; exact alive
  have qAddr : q.nr 44 = addr := (keepQ 44).trans pointer
  have qBook := book.unchanged qNat qReal ((keepQ 2).trans (keepU 2 (by decide)))
    ((keepQ 56).trans (keepU 56 (by decide))) ((keepQ 59).trans (keepU 59 (by decide)))
  have qPath : f^[1+a] s = q := by rw [Function.iterate_add_apply f 1,Function.iterate_one]
  have abstract := book.rows (s.nr 1) (s.nr 34) (allocated.2.trans_le fits)
  have rings := book.ring (s.nr 1) allocated.1 allocated.2
  cases value : row (s.nr 1) (s.nr 34) with
  | none =>
    rw [value] at abstract
    have absent : addr ∉ nodes (s.nr 1) := by
      have same := rings.2.2.1 (s.nr 34)
      simpa [addr,value] using same
    have sameRow : ledgerEraseRow row (s.nr 1) (s.nr 34) = row := by
      simp [ledgerEraseRow,← value,Function.update_eq_self]
    have sameRing : Function.update nodes (s.nr 1) ((nodes (s.nr 1)).erase addr) = nodes := by
      rw [List.erase_of_not_mem absent,Function.update_eq_self]
    refine ⟨1+a,by dsimp [a]; omega,?_⟩
    rw [qPath,sameRow,sameRing]
    refine ⟨?_,qAlive,qAddr,by rw [qNat],qBook,PackedLedgerFrame.unchanged qNat qReal,?_⟩
    · rw [qView,if_pos abstract]
    · intro j valid
      exact (keepQ j).trans (keepU j valid)
  | some edge =>
    rw [value] at abstract
    obtain ⟨p,atP,_⟩ := abstract
    have positive : s.nm addr ≠ 0 := by change s.nm addr = p+1 at atP; omega
    have qAt : q.pc = pre.length+33 := by rw [qView,if_neg positive]
    have qBits := (keepQ 2).trans (keepU 2 (by decide))
    have qFloor := (keepQ 56).trans (keepU 56 (by decide))
    have qSlot := (keepQ 1).trans (keepU 1 (by decide))
    have qNext := (keepQ 59).trans (keepU 59 (by decide))
    have qStride := (keepQ 41).trans (keepU 41 (by decide))
    have qIndex := (keepQ 34).trans (keepU 34 (by decide))
    have qPointer : q.nr 44 = ledgerRowAddress (q.nr 2) (q.nr 56) (s.nr 1) (s.nr 34+1) 0 := by
      simpa only [qBits,qFloor] using qAddr
    have qAllocated : 2 ≤ s.nr 1 ∧ s.nr 1 < q.nr 59 := by rwa [qNext]
    have qRoom : q.nr 59 ≤ 2^q.nr 2 := by rwa [qNext,qBits]
    have present : (row (s.nr 1) (s.nr 34)).isSome = true := by simp [value]
    obtain ⟨position,ready⟩ := qBook.erase_ready (s.nr 1) (s.nr 34) qAllocated (qAllocated.2.trans_le qRoom)
      present qPointer (by rwa [qNat,qFloor]) (by rwa [qStride,qBits])
    obtain ⟨atRead,stillLive,count,output,changes,positions,keep⟩ :=
      reconcileIndexedRow_erase pre post next q qAt qAlive position ready
    let b := 8*s.nr 2+71
    have bEq : 8*q.nr 2+71 = b := by simp [qBits,b]
    rw [bEq] at atRead stillLive count output changes positions keep
    let t := f^[b] q
    have committed := qBook.erase_physical (s.nr 1) (s.nr 34) position qAllocated qRoom present qPointer ready
      (keep 2 (by decide)) (keep 56 (by decide)) (keep 59 (by decide)) count output positions
      (fun i hi => changes i (ready.room.trans_le hi))
    have frame := (PackedLedgerFrame.unchanged (height := 0) qNat qReal).trans
      (PackedLedgerFrame.erase ready changes) qBits qFloor
    have arrive : f^[b+(1+a)] s = t := by rw [Function.iterate_add_apply f b,qPath]
    refine ⟨b+(1+a),by dsimp [a,b]; omega,?_⟩
    rw [arrive]
    refine ⟨atRead,stillLive,(keep 44 (by decide)).trans qAddr,by rw [count,qNat]; omega,?_,?_,?_⟩
    · simpa only [qAddr] using committed
    · have frameAt : PackedLedgerFrame s t (max 0 (q.nm 0)) := frame
      rwa [qNat,Nat.zero_max] at frameAt
    · intro j safe
      have expanded : ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61] : List ℕ).Sublist
          [1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] := by decide
      have retained : t.nr j = q.nr j := keep j (expanded.subset safe)
      exact retained.trans ((keepQ j).trans (keepU j safe))

private theorem projectBranch_ticks (u v : ℕ) : (if u ≤ v then 2 else 1) ≤ 2 := by
  split <;> decide

/-- Replace one packed contribution with the edge at the same index in
the parked child. Missing rows and self-loops leave the slot vacant. -/
private theorem reconcileIndexedRow_replace (pre post : List ArithmeticInstruction) (next childPC : ℕ)
    (s : ArithmeticState) (row : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (parents : List ℕ)
    (pc : s.pc = pre.length) (live : s.halted = false) (book : SchedulerLedgerContents s row nodes)
    (allocated : 2 ≤ s.nr 1 ∧ s.nr 1 < s.nr 59) (fits : s.nr 59 ≤ 2^s.nr 2)
    (ledgerStride : s.nr 41 = 8*2^s.nr 2) (childStride : s.nr 61 = 2*2^s.nr 2)
    (head : s.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) 0 0)
    (height : s.nr 36 = (readOutput (activeChildState s childPC)).length)
    (arrays : ChildArray s.nm (s.nr 19+4) parents.length parents)
    (arrayRoom : s.nr 19+4+parents.length ≤ s.nr 56)
    (separated : 3*(s.nm 0+1) < s.nr 19+4) (space : 3*(s.nm 0+1) < s.nr 56)
    (vertices : ∀ i (hi : i < (readOutput (activeChildState s childPC)).length),
      let e := (readOutput (activeChildState s childPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length) :
    let f := arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post)
    let value := ((readOutput (activeChildState s childPC))[s.nr 34]?).bind (projectLedgerEdge parents)
    let nextRows := Function.update row (s.nr 1) (Function.update (row (s.nr 1)) (s.nr 34) value)
    ∃ ticks ≤ 28*s.nr 2+192, ∃ newNodes,
      let t := f^[ticks] s
      t.pc = next ∧ t.halted = false ∧ t.nm 0 ≤ s.nm 0+1 ∧
      SchedulerLedgerContents t nextRows newNodes ∧ PackedLedgerFrame s t (s.nm 0+1) ∧
      (∀ j, j ∈ ([1,2,19,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61] : List ℕ) →
        t.nr j = s.nr j) := by
  let f := arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post)
  let ctx := s.nr 1
  let index := s.nr 34
  let p := ledgerRowAddress (s.nr 2) (s.nr 56) ctx (index+1) 0
  let cleared := ledgerEraseRow row ctx index
  let prev := readOutput (activeChildState s childPC)
  let nextRows := Function.update row ctx (Function.update (row ctx) index (prev[index]?.bind (projectLedgerEdge parents)))
  obtain ⟨a,ca,pcA,liveA,pointerA,countA,bookA,frameA,keepA⟩ := reconcileIndexedRow_clear pre post next s row nodes
    pc live book allocated fits ledgerStride (by omega)
  let u := f^[a] s
  let savedNodes := Function.update nodes ctx ((nodes ctx).erase p)
  let q := f^[2] u
  have boundary := reconcileIndexedRow_afterErase pre post next u pcA liveA
  have qView : q = {u with pc := if s.nr 36 ≤ s.nr 34 then next else pre.length+112,nr := Function.update u.nr 8 1} := by
    have high : u.nr 36 = s.nr 36 := keepA 36 (by decide)
    have indexEq : u.nr 34 = s.nr 34 := keepA 34 (by decide)
    change q = {u with pc := if u.nr 36 ≤ u.nr 34 then next else pre.length+112,nr := Function.update u.nr 8 1} at boundary
    rwa [high,indexEq] at boundary
  have qKeep (j : ℕ) (safe : j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61] : List ℕ)) :
      q.nr j = s.nr j := by
    rw [qView]
    have ne : j ≠ 8 := by
      rintro rfl
      simp at safe
    change Function.update u.nr 8 1 j = s.nr j
    rw [Function.update_of_ne ne]
    exact keepA j safe
  have qNat : q.nm = u.nm := by rw [qView]
  have qReal : q.rm = u.rm := by rw [qView]
  have qAlive : q.halted = false := by rw [qView]; exact liveA
  have qPointer : q.nr 44 = p := by
    rw [qView]
    exact pointerA
  have qBook : SchedulerLedgerContents q cleared savedNodes :=
    bookA.unchanged qNat qReal (by rw [qView]; rfl) (by rw [qView]; rfl) (by rw [qView]; rfl)
  have qFrame : PackedLedgerFrame s q (s.nm 0) := by
    have frameU : PackedLedgerFrame s u (s.nm 0) := frameA
    exact ⟨fun i low high => by rw [qNat,qReal]; exact frameU.arrays i low high,
      fun ctx fits live i => by rw [qNat,qReal]; exact frameU.child ctx fits live i,
      fun i => by rw [qNat]; exact frameU.log i,
      fun i safe => by rw [qNat,qReal]; exact frameU.coordinator i safe⟩
  have qPath : f^[2+a] s = q := Function.iterate_add_apply f 2 a s
  have finishEmpty (ticks : ℕ) (t : ArithmeticState) (path : f^[ticks] s = t)
      (cost : ticks ≤ 28*s.nr 2+192) (out : t.pc = next) (alive : t.halted = false)
      (count : t.nm 0 ≤ s.nm 0) (bookT : SchedulerLedgerContents t cleared savedNodes)
      (frame : PackedLedgerFrame s t (s.nm 0))
      (keep : ∀ j, j ∈ ([1,2,19,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61] : List ℕ) → t.nr j = s.nr j)
      (empty : prev[index]?.bind (projectLedgerEdge parents) = none) :
      ∃ ticks ≤ 28*s.nr 2+192, ∃ newNodes,
        let t := f^[ticks] s
        t.pc = next ∧ t.halted = false ∧ t.nm 0 ≤ s.nm 0+1 ∧
        SchedulerLedgerContents t nextRows newNodes ∧ PackedLedgerFrame s t (s.nm 0+1) ∧
        (∀ j, j ∈ ([1,2,19,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61] : List ℕ) →
          t.nr j = s.nr j) := by
    have same : nextRows = cleared := by simp [nextRows,cleared,empty,ledgerEraseRow]
    refine ⟨ticks,cost,savedNodes,?_⟩
    rw [path,same]
    exact ⟨out,alive,by omega,bookT,frame.weaken (by omega),keep⟩
  have qRelevant (j : ℕ) (h : j ∈ ([1,2,19,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61] : List ℕ)) :
      q.nr j = s.nr j := by
    have included : ([1,2,19,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61] : List ℕ).Sublist
        [1,2,12,19,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61] := by decide
    exact qKeep j (included.subset h)
  change ∃ ticks ≤ 28*s.nr 2+192, ∃ newNodes, let t := f^[ticks] s; t.pc = next ∧
    t.halted = false ∧ t.nm 0 ≤ s.nm 0+1 ∧ SchedulerLedgerContents t nextRows newNodes ∧ _
  by_cases gone : s.nr 36 ≤ s.nr 34
  · apply finishEmpty (2+a) q qPath (by omega) (by rw [qView,if_pos gone]) qAlive
      (by rw [qNat]; exact countA) qBook qFrame qRelevant
    have past : prev.length ≤ index := by simpa [prev,index,height] using gone
    simp [List.getElem?_eq_none past]
  · have qAt : q.pc = pre.length+112 := by rw [qView,if_neg gone]
    have slotValid : ctx < 2^s.nr 2 := allocated.2.trans_le fits
    have childSame : readOutput (activeChildState q childPC) = prev := by
      have views : contextBankView q.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx ∧
          contextBankView q.rm (s.nr 56) (s.nr 2) ctx = contextBankView s.rm (s.nr 56) (s.nr 2) ctx :=
        ⟨funext fun i => (qFrame.child ctx slotValid (by omega) i).1,
          funext fun i => (qFrame.child ctx slotValid (by omega) i).2⟩
      simp [activeChildState,prev,readOutput,qKeep 56 (by decide),qKeep 2 (by decide),qKeep 1 (by decide),ctx,views]
    have within : index < prev.length := by simpa [prev,index,← height] using Nat.lt_of_not_ge gone
    have withinQ : q.nr 34 < (readOutput (activeChildState q childPC)).length := by rwa [childSame,qKeep 34 (by decide)]
    have qParents : ChildArray q.nm (q.nr 19+4) parents.length parents := by
      rw [qKeep 19 (by decide)]
      refine ⟨arrays.length_eq,fun i hi => ?_⟩
      exact (qFrame.arrays _ (by omega) (by omega)).1.trans (arrays.cells i hi)
    let edge := prev[index]'within
    obtain ⟨eu,ev⟩ := vertices index within
    have eqEdge : (readOutput (activeChildState q childPC))[q.nr 34]'withinQ = edge := by
      simp [edge,childSame,qKeep 34 (by decide),index]
    have projected := reconcileIndexedRow_loadProjected pre post next childPC q qAt qAlive
      (by rwa [qKeep 61 (by decide),qKeep 2 (by decide)]) withinQ parents qParents
      (by rwa [eqEdge]) (by rwa [eqEdge])
    let b := 8*s.nr 2+42
    rw [qKeep 2 (by decide)] at projected
    let r := f^[b] q
    let contracted := {edge with u := parents[edge.u]'eu,v := parents[edge.v]'ev}
    obtain ⟨cached,atTest,rAlive,rNat,rReal,rKeep⟩ := projected
    have cachedAt : cachedRow r = contracted := by
      change cachedRow r = _ at cached
      simpa only [contracted,eqEdge] using cached
    have bPath : f^[b+(2+a)] s = r := by rw [Function.iterate_add_apply f b,qPath]
    have relation : prev[index]?.bind (projectLedgerEdge parents) =
        (if contracted.u = contracted.v then none else some contracted) := by
      rw [List.getElem?_eq_getElem within]
      change projectLedgerEdge parents edge = _
      have edgeU : edge.u < parents.length := eu
      have edgeV : edge.v < parents.length := ev
      simp only [projectLedgerEdge]
      rw [List.getElem?_eq_getElem edgeU,List.getElem?_eq_getElem edgeV]
      rfl
    let c := if r.nr 14 ≤ r.nr 15 then 2 else 1
    let v := f^[c] r
    have vEq : v = {r with pc := if contracted.u = contracted.v then next else pre.length+162} := by
      have check := reconcileIndexedRow_afterProject pre post next r atTest rAlive
      have uValue : r.nr 14 = contracted.u := congrArg Edge.u cachedAt
      have vValue : r.nr 15 = contracted.v := congrArg Edge.v cachedAt
      change v = {r with pc := if r.nr 14 = r.nr 15 then next else pre.length+162} at check
      rwa [uValue,vValue] at check
    have vNat : v.nm = q.nm := by rw [vEq]; exact rNat
    have vReal : v.rm = q.rm := by rw [vEq]; exact rReal
    have vAlive : v.halted = false := by rw [vEq]; exact rAlive
    have vKeep (j : ℕ) (safe : j ∈ ([1,2,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] : List ℕ)) :
        v.nr j = q.nr j := by
      rw [vEq]
      have preserved : j = 1 ∨ j = 2 ∨ 16 ≤ j := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
        omega
      exact rKeep j preserved
    have vBook := qBook.unchanged vNat vReal (vKeep 2 (by decide)) (vKeep 56 (by decide)) (vKeep 59 (by decide))
    have vFrame : PackedLedgerFrame s v (s.nm 0) := by
      exact ⟨fun i low high => by rw [vNat,vReal]; exact qFrame.arrays i low high,
        fun ctx fits live i => by rw [vNat,vReal]; exact qFrame.child ctx fits live i,
        fun i => by rw [vNat]; exact qFrame.log i,
        fun i safe => by rw [vNat,vReal]; exact qFrame.coordinator i safe⟩
    have vCount : v.nm 0 ≤ s.nm 0 := by rw [vNat,qNat]; exact countA
    have vRelevant (j : ℕ) (h : j ∈ ([1,2,19,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61] : List ℕ)) :
        v.nr j = s.nr j := by
      have included : ([1,2,19,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61] : List ℕ).Sublist
          [1,2,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] := by decide
      have keep : v.nr j = q.nr j := vKeep j (included.subset h)
      exact keep.trans (qRelevant j h)
    have cBound : c ≤ 2 := projectBranch_ticks (r.nr 14) (r.nr 15)
    have cPath : f^[c+(b+(2+a))] s = v := by rw [Function.iterate_add_apply f c,bPath]
    by_cases loop : contracted.u = contracted.v
    · have cost : c+(b+(2+a)) ≤ 28*s.nr 2+192 := by
        have bCost : b = 8*s.nr 2+42 := rfl
        omega
      exact finishEmpty _ v cPath cost (by rw [vEq,if_pos loop]) vAlive
        vCount vBook vFrame vRelevant (by rw [relation,if_pos loop])
    · have vPos : v.pc = pre.length+162 := by rw [vEq,if_neg loop]
      have vPointer : v.nr 44 = ledgerRowAddress (v.nr 2) (v.nr 56) ctx (index+1) 0 := by
        rw [vKeep 44 (by decide),qPointer,vRelevant 2 (by decide),vRelevant 56 (by decide)]
      have vHead : v.nr 45 = ledgerRowAddress (v.nr 2) (v.nr 56) ctx 0 0 := by
        rw [vRelevant 45 (by decide),vRelevant 2 (by decide),vRelevant 56 (by decide),head]
      have vSlot : 2 ≤ ctx ∧ ctx < v.nr 59 := by rwa [vRelevant 59 (by decide)]
      have vFit : v.nr 59 ≤ 2^v.nr 2 := by rwa [vRelevant 59 (by decide),vRelevant 2 (by decide)]
      have vVacant : cleared ctx index = none := by simp [cleared,ledgerEraseRow]
      have vStride : v.nr 41 = 8*2^v.nr 2 := by rwa [vRelevant 41 (by decide),vRelevant 2 (by decide)]
      have vRoom : 3*(v.nm 0+1) < v.nr 56 := by rw [vRelevant 56 (by decide)]; omega
      obtain ⟨pn,hn,nn,fresh⟩ := vBook.append_ready ctx index vSlot (vSlot.2.trans_le vFit) vVacant vPointer vHead vStride
      obtain ⟨out,alive,output,banks,positions,registers⟩ := reconcileIndexedRow_append
        pre post next v vPos vAlive vRoom vStride pn hn nn fresh vBook.positions
      let d := 4*v.nr 2+48
      let t := f^[d] v
      have update := vBook.append_physical ctx index vSlot vFit vVacant vPointer vHead vStride
        (registers 2 (by decide)) (registers 56 (by decide)) (registers 59 (by decide))
        output positions (fun i hi => banks i (vRoom.trans_le hi))
      have cachedV : cachedRow v = contracted := by
        rw [vEq]
        exact cachedAt
      have overwrite : ledgerInsertRow cleared ctx index (cachedRow v) = nextRows := by
        simp [nextRows,relation,loop,cachedV,cleared,ledgerInsertRow,ledgerEraseRow,Function.update_idem]
      have frame := (vFrame.trans (PackedLedgerFrame.append vRoom vStride pn hn nn banks)
        (vRelevant 2 (by decide)) (vRelevant 56 (by decide))).weaken (by omega : max (s.nm 0) (v.nm 0+1) ≤ s.nm 0+1)
      have size : t.nm 0 = v.nm 0+1 := by
        have outLength := congrArg List.length output
        change (readOutput t).length = (readOutput v ++ [cachedRow v]).length at outLength
        simpa only [readOutput,List.length_map,List.length_range,List.length_append,List.length_singleton] using outLength
      have total : d+(c+(b+(2+a))) ≤ 28*s.nr 2+192 := by
        have bCost : b = 8*s.nr 2+42 := rfl
        have dCost : d = 4*s.nr 2+48 := by
          change 4*v.nr 2+48 = _
          rw [vRelevant 2 (by decide)]
        omega
      refine ⟨d+(c+(b+(2+a))),total,Function.update savedNodes ctx (v.nr 44::savedNodes ctx),?_⟩
      rw [Function.iterate_add_apply f d,cPath]
      have tCount : t.nm 0 ≤ s.nm 0+1 := size.le.trans (Nat.add_le_add_right vCount 1)
      refine ⟨out,alive,tCount,overwrite ▸ update,frame,?_⟩
      intro j safe
      have included : ([1,2,19,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61] : List ℕ).Sublist
          [1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] := by decide
      exact (registers j (included.subset safe)).trans (vRelevant j safe)

private theorem schedulerReconcile_stepRow (pre post : List ArithmeticInstruction) (dispatch childPC : ℕ)
    (s : ArithmeticState) (row : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (parents : List ℕ)
    (pc : s.pc = pre.length+108) (live : s.halted = false) (book : SchedulerLedgerContents s row nodes)
    (allocated : 2 ≤ s.nr 1 ∧ s.nr 1 < s.nr 59) (fits : s.nr 59 ≤ 2^s.nr 2)
    (ledgerStride : s.nr 41 = 8*2^s.nr 2) (childStride : s.nr 61 = 2*2^s.nr 2)
    (head : s.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) 0 0)
    (height : s.nr 36 = (readOutput (activeChildState s childPC)).length)
    (arrays : ChildArray s.nm (s.nr 19+4) parents.length parents)
    (arrayRoom : s.nr 19+4+parents.length ≤ s.nr 56)
    (separated : 3*(s.nm 0+1) < s.nr 19+4) (space : 3*(s.nm 0+1) < s.nr 56)
    (vertices : ∀ i (hi : i < (readOutput (activeChildState s childPC)).length),
      let e := (readOutput (activeChildState s childPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length) :
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let value := ((readOutput (activeChildState s childPC))[s.nr 34]?).bind (projectLedgerEdge parents)
    let nextRows := Function.update row (s.nr 1) (Function.update (row (s.nr 1)) (s.nr 34) value)
    ∃ ticks ≤ 28*s.nr 2+197, ∃ newNodes,
      let t := f^[ticks] s
      t.pc = pre.length+(if s.nr 51 = 0 then 51 else 54) ∧
      t.halted = false ∧ t.nr 8 = 0 ∧ t.nr 52 = s.nr 52+(if s.nr 51 = 0 then 1 else 0) ∧
      t.nm 0 ≤ s.nm 0+1 ∧ SchedulerLedgerContents t nextRows newNodes ∧ PackedLedgerFrame s t (s.nm 0+1) ∧
      (∀ j, j ∈ ([1,2,19,27,28,34,35,36,37,38,39,40,41,45,51,56,57,58,59,60,61] : List ℕ) →
        t.nr j = s.nr j) := by
  let block := schedulerReconcileCode pre.length dispatch
  let f := arithmeticStep (pre ++ block ++ post)
  let entry := pre ++ block.take 108
  let suffix := block.drop 321 ++ post
  have entryLength : entry.length = pre.length+108 := by simp [entry,block,schedulerReconcileCode_length]
  have shape : pre ++ block ++ post = entry ++ reconcileIndexedRowCode entry.length (pre.length+321) ++ suffix := by
    have chunk : (block.drop 108).take 213 = reconcileIndexedRowCode (pre.length+108) (pre.length+321) := by
      change ((schedulerReconcileCode pre.length dispatch).drop 108).take 213 = _
      generalize pre.length = base
      rfl
    have first := List.take_append_drop 108 block
    have second := List.take_append_drop 213 (block.drop 108)
    rw [chunk,List.drop_drop] at second
    have splitBlock : block = block.take 108 ++ (reconcileIndexedRowCode (pre.length+108) (pre.length+321) ++ block.drop 321) :=
      first.symm.trans (congrArg (block.take 108 ++ ·) second.symm)
    rw [entryLength]
    simpa only [entry,suffix,List.append_assoc] using congrArg (fun code => pre ++ code ++ post) splitBlock
  have replaced := reconcileIndexedRow_replace entry suffix (pre.length+321) childPC s row nodes parents
    (pc.trans entryLength.symm) live book allocated fits ledgerStride childStride head height arrays arrayRoom separated space vertices
  dsimp only at replaced
  rw [← shape] at replaced
  obtain ⟨ticks,cost,newNodes,arrived,alive,size,table,frame,keep⟩ := replaced
  let q := f^[ticks] s
  have qMode : q.nr 51 = s.nr 51 := keep 51 (by decide)
  have qCursor : q.nr 52 = s.nr 52 := keep 52 (by decide)
  have later := schedulerReconcile_continue pre post dispatch q arrived alive
  change (if q.nr 51 = 0 then f^[5] q = _ else f^[2] q = _) at later
  rw [qMode,qCursor] at later
  let extra := if s.nr 51 = 0 then 5 else 2
  let t := f^[extra] q
  have shapeT : t = {q with
      pc := pre.length+(if s.nr 51 = 0 then 51 else 54)
      nr := if s.nr 51 = 0 then Function.update (Function.update (Function.update q.nr 8 0) 9 1) 52 (s.nr 52+1)
        else Function.update q.nr 8 0} := by
    change f^[extra] q = _
    by_cases h : s.nr 51 = 0 <;> simpa only [extra,h,if_true,if_false] using later
  have tKeep (j : ℕ) (safe : j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 52) : t.nr j = q.nr j := by
    rw [shapeT]
    by_cases h : s.nr 51 = 0 <;> simp [h,safe.1,safe.2.1,safe.2.2]
  have countTicks : extra ≤ 5 := by dsimp [extra]; split <;> decide
  refine ⟨extra+ticks,by omega,newNodes,?_⟩
  have finished : f^[extra+ticks] s = t := Function.iterate_add_apply f extra ticks s
  rw [finished]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [shapeT]
  · rw [shapeT]; exact alive
  · rw [shapeT]; split <;> simp
  · rw [shapeT]; by_cases h : s.nr 51 = 0 <;> simp [h,qCursor]
  · rw [shapeT]; exact size
  · exact table.unchanged (by rw [shapeT]) (by rw [shapeT]) (tKeep 2 (by decide))
      (tKeep 56 (by decide)) (tKeep 59 (by decide))
  · have packed : PackedLedgerFrame s q (s.nm 0+1) := frame
    rw [shapeT]
    exact ⟨packed.arrays,packed.child,packed.log,packed.coordinator⟩
  · intro j safe
    have outside : j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 52 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
      omega
    have included : ([1,2,19,27,28,34,35,36,37,38,39,40,41,45,51,56,57,58,59,60,61] : List ℕ).Sublist
        [1,2,19,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61] := by decide
    exact (tKeep j outside).trans (keep j (included.subset safe))

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

theorem solution : scheduler_child_commit_proposition_2 :=
  @schedulerReconcile_stepRow

#print axioms solution
