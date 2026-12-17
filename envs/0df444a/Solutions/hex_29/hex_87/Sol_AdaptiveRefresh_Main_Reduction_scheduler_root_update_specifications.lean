-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_root_update_specifications
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-17T00:29:49.384258+00:00
-- url     : https://prove2.me/submissions/cc39a371-bd04-4324-961e-a3ddc2257fc4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_31.hex_f7.Def_AdaptiveRefresh_Main_Reduction_SchedulerRootUpdate
import Theorems.hex_42.hex_27.Thm_AdaptiveRefresh_Main_Reduction_scheduler_root_delivery_specifications
import Theorems.hex_21.hex_6b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_later_frame_specifications
import Theorems.hex_7a.hex_a9.Thm_AdaptiveRefresh_Main_Reduction_scheduler_installed_runs_specifications
import Theorems.hex_30.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_boundaries_specifications
import Theorems.hex_8a.hex_75.Thm_AdaptiveRefresh_Main_Reduction_scheduler_checkpoint_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications
import Theorems.hex_75.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_execution_specifications
import Theorems.hex_7e.hex_ec.Thm_AdaptiveRefresh_Main_Reduction_scheduler_program_entry_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications
import Theorems.hex_65.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_cost_specifications
import Theorems.hex_49.hex_3e.Thm_AdaptiveRefresh_Main_Reduction_tape_replay_specifications
import Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction



set_option linter.defProp false in
private abbrev schedulerPublish_resumeRoot := @scheduler_root_delivery_specifications.2

set_option linter.defProp false in
private abbrev SamplerMatchesPiece.valid_edits := @scheduler_later_frame_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_initial_replay_entry_specifications := @scheduler_dense_boundaries_specifications.1

set_option linter.defProp false in
private abbrev schedulerRun_window_past_entry := @scheduler_initial_replay_entry_specifications.2.2.1

set_option linter.defProp false in
private abbrev schedulerDecompositionCallback_keeps_slot := @scheduler_initial_replay_entry_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_installed_control_specifications := @scheduler_installed_runs_specifications.1

set_option linter.defProp false in
private abbrev scheduler_native_activation_specifications := @scheduler_installed_runs_specifications.2.1

set_option linter.defProp false in
private abbrev bernsteinCallback_strength := @scheduler_installed_control_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinNative_strength := @scheduler_installed_control_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_routed_activation := @scheduler_native_activation_specifications.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev schedulerCounter_of_no_draw := @scheduler_native_activation_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev onlineStep_live_work := @scheduler_native_activation_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_source_checkpoint_specifications := @scheduler_checkpoint_specifications.1

set_option linter.defProp false in
private abbrev scheduler_replay_reach_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_sampler_archive_specifications := @scheduler_checkpoint_specifications.2.1

set_option linter.defProp false in
private abbrev scheduler_slot_observation_specifications := @scheduler_checkpoint_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_delivery_certificate_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_ledger_observation_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSourceYield.resume := @scheduler_source_checkpoint_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev sourceCheckpoint_advance := @scheduler_source_checkpoint_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSourceContinuation.next := @scheduler_source_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev sourceCheckpoint_checkedAdvance := @scheduler_source_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinReplayReach.advance := @scheduler_replay_reach_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.keep := @scheduler_sampler_archive_specifications.2.1

set_option linter.defProp false in
private abbrev bernsteinMonitor_reached := @scheduler_slot_observation_specifications.1

set_option linter.defProp false in
private abbrev bernsteinMonitor_callback_step := @scheduler_slot_observation_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinMonitor_no_callbacks := @scheduler_slot_observation_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinSlotObservation.renew := @scheduler_delivery_certificate_specifications.1

set_option linter.defProp false in
private abbrev bernsteinMonitor_advance_counter := @scheduler_delivery_certificate_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinLedgerObservation.private_step_at := @scheduler_ledger_observation_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_quiet_control_specifications := @scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1

set_option linter.defProp false in
private abbrev BernsteinCheckpointTime.extend := @scheduler_quiet_control_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.no_draw := @scheduler_quiet_control_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.preserve_coordinator := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerRouted_of_no_draw := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev rootUpdate_noDraw_of_equal_count := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev deliver_empty_message := @scheduler_yield_guard_specifications.1

set_option linter.defProp false in
private abbrev onlineRun_same_outputs_graph := @scheduler_yield_guard_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev pausedYield_visible_frame := @scheduler_yield_guard_specifications.2.2.1

set_option linter.defProp false in
private abbrev bernsteinGuardedBlock_transfer := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein_no_draw_prefix := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev resumeYield_no_charge := @scheduler_yield_guard_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev StoredChild.preserve_bank := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev StoredChild.readOutput := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev ChildInputArrays.preserve_ranges := @scheduler_child_input_specifications.{0, 0}.2.2.2.2.1

set_option linter.defProp false in
private abbrev rootUpdate_ledger_address_outside_io := @scheduler_ledger_specifications.2.2.1

set_option linter.defProp false in
private abbrev rootUpdate_le_contextAddress := @scheduler_memory_kernel_specifications.{0, 0, 0, 0}.1

set_option linter.defProp false in
private abbrev rootUpdate_pieceEditRecords_sum_of_decode := @piece_batch_specifications.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev rootUpdate_checkpoints_of_grouped_edits := @piece_batch_specifications.2.2.1

set_option linter.defProp false in
private abbrev scheduler_root_update_charge := @scheduler_cost_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev rootUpdate_onlineStep_outputs_prefix := @tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev rootUpdate_interaction_outputs_prefix := @tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev rootUpdate_onlineStep_yield_outputs := @tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SamplerMatchesPiece.fold_advance := @scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev schedulerDecompositionCallback_ready := @scheduler_frame_execution_specifications.2.2.2.2

set_option linter.defProp false in
private abbrev schedulerDecompositionCallback_targets_after_entry := @scheduler_program_entry_specifications.2.2.1

theorem schedulerBlock_instruction
    {P pre block post : OnlineProgram} (layout : P = pre++block++post)
    {test : ArithmeticInstruction → Prop}
    (scope : ∀ inst ∈ block, ∃ op : ArithmeticInstruction, inst = .core op ∧ test op)
    {pc : ℕ} (lower : pre.length ≤ pc) (upper : pc < pre.length+block.length) :
    ∃ op : ArithmeticInstruction, P[pc]? = some (.core op) ∧ test op := by
  have inside : pc-pre.length < block.length := by omega
  obtain ⟨op,instruction,unchanged⟩ := scope _ (List.getElem_mem (l := block) inside)
  refine ⟨op,?_,unchanged⟩
  rw [layout,List.append_assoc,List.getElem?_append_right lower,List.getElem?_append_left inside,
    List.getElem?_eq_getElem inside,instruction]

private noncomputable def SchedulerLiveLedger.after_root {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (metaReg : t.nr 57 = s.nr 57) (next : t.nr 59 = s.nr 59)
    (visible : readOutput t = readOutput s)
    (coordinator : ∀ i, (∀ k, i ≠ 8*k+5) →
      contextBankView t.nm (s.nr 56) (s.nr 2) 0 i = contextBankView s.nm (s.nr 56) (s.nr 2) 0 i)
    (images : ∀ ctx < 2^s.nr 2, 2 ≤ ctx → ∀ i,
      contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
      contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i)
    (metadata : ∀ b ∈ batches, ∀ j : Fin 9,
      t.nm (metadataHead (atContext s (live.slot b.start.key))+j.val) =
        s.nm (metadataHead (atContext s (live.slot b.start.key))+j.val)) :
    SchedulerLiveLedger regs batches t where
  slot := live.slot
  paused := live.paused
  buffers := fun k => {live.buffers k with nm := t.nm,rm := t.rm,nr := Function.update (live.buffers k).nr 56 (t.nr 56)}
  rows := live.rows
  nodes := live.nodes
  directory := fun key => by
    have bank := coordinator (2*(2*key)) (by intro j conflict; omega)
    rw [show pieceContextAddress t key = pieceContextAddress s key by simp [pieceContextAddress,pieceDirectoryAddress,bits,floor]]
    have same : t.nm (pieceContextAddress s key) = s.nm (pieceContextAddress s key) := by
      exact bank
    exact same.trans (live.directory key)
  keys := live.keys
  slots := live.slots
  absent := live.absent
  allocated := fun b hb => by simpa [next] using live.allocated b hb
  nextFits := by rw [bits,next]; exact live.nextFits
  children := fun b hb => by
    have allocated := live.allocated b hb
    have preserve := images (live.slot b.start.key) (allocated.2.trans_le live.nextFits) allocated.1
    exact (live.children b hb).preserve_bank floor bits (funext fun i => (preserve i).1) (funext fun i => (preserve i).2)
  metadata := fun b hb j => by
    have keep := (metadata b hb j).trans (live.metadata b hb j)
    have distinct : childMetadataRegisters[j.val]'j.isLt ≠ 56 := by fin_cases j <;> decide
    simpa [metadataHead,atContext,metaReg,Function.update_of_ne distinct] using keep
  bufferBanks := fun _ _ => ⟨rfl,rfl,by simp⟩
  graph := live.graph
  projected := live.projected
  inactive := live.inactive
  ledger := live.ledger.preserve_coordinator bits floor next visible (fun i tag => coordinator i (by intro k eq; omega))

private theorem sourceRun_outputs_prefix (P : OnlineProgram) (n m T : ℕ) (φ : ℝ)
    (G : Graph) (strategy : Strategy) (tape : BucketTape) (s : InteractionState)
    {a b : ℕ} (order : a ≤ b) :
    let run := onlineStep P n m 0 T φ G false strategy tape
    (run^[a] s).outputs <+: (run^[b] s).outputs := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction extra with
  | zero => simpa only [Nat.add_zero] using List.prefix_rfl
  | succ extra ih =>
    dsimp only at ih ⊢
    rw [Nat.add_succ,Function.iterate_succ_apply']
    exact ih.trans (rootUpdate_onlineStep_outputs_prefix P n m 0 T φ G false strategy tape _)

theorem bernsteinSource_extend_unitPrefix
    {P : OnlineProgram} {φ : ℝ} {n m T : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    (start ticks : ℕ)
    (unitPrefix : ∀ i ≤ start, UnweightedInput (interaction P n m 0 T φ G false strategy tape i).G)
    (same : let ch := interaction P n m 0 T φ G false strategy tape start
      ((onlineStep P n m 0 T φ G false strategy tape)^[ticks] ch).outputs = ch.outputs) :
    ∀ i ≤ ticks+start, UnweightedInput (interaction P n m 0 T φ G false strategy tape i).G := by
  let ch := interaction P n m 0 T φ G false strategy tape start
  let run := onlineStep P n m 0 T φ G false strategy tape
  intro i bound
  by_cases old : i ≤ start
  · exact unitPrefix i old
  · have steps : i-start ≤ ticks := by omega
    have priorOutputs := sourceRun_outputs_prefix P n m T φ G strategy tape ch steps
    have baseline := sourceRun_outputs_prefix P n m T φ G strategy tape ch (Nat.zero_le (i-start))
    change (run^[ticks] ch).outputs = ch.outputs at same
    change (run^[i-start] ch).outputs <+: (run^[ticks] ch).outputs at priorOutputs
    rw [same] at priorOutputs
    change ch.outputs <+: (run^[i-start] ch).outputs at baseline
    have output : (run^[i-start] ch).outputs = ch.outputs :=
      List.IsPrefix.eq_of_length_le priorOutputs (List.IsPrefix.length_le baseline)
    have graph := onlineRun_same_outputs_graph ch (i-start) output
    have native : run^[i-start] ch = interaction P n m 0 T φ G false strategy tape i := by
      change run^[i-start] (run^[start] ({G := G} : InteractionState)) = run^[i] {G := G}
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : start ≤ i)]
    change (run^[i-start] ch).G = ch.G at graph
    rw [← native,graph]
    exact unitPrefix start le_rfl

theorem BernsteinSourceYield.advance_unit
    {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape root)
    (before : ∀ i ≤ source.tick, UnweightedInput (interaction P n m 0 T φ G false strategy tape i).G)
    (message : EncodedUpdate) (reply : strategy root.history = message)
    (accepted : UnweightedInput (resumeYield n m 0 T false root message).G) (ticks : ℕ)
    (silent : ((onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false root message)).outputs =
      (resumeYield n m 0 T false root message).outputs) :
    ∀ i ≤ ticks+(source.tick+1), UnweightedInput (interaction P n m 0 T φ G false strategy tape i).G := by
  have resumed := source.resume message reply
  apply bernsteinSource_extend_unitPrefix (source.tick+1) ticks
  · intro i hi
    by_cases earlier : i ≤ source.tick
    · exact before i earlier
    · have atDelivery : i = source.tick+1 := by omega
      rwa [atDelivery,← resumed]
  · rwa [← resumed]

theorem scheduler_decomposer_next_frame (P : OnlineProgram) (n m T : ℕ)
    (C φ : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (start finish : ℕ)
    (pieces : List ExpanderPiece) (frame : Snapshot) (remaining : List Snapshot)
    (trail : (interaction P n m 0 T φ G false S tape finish).outputs =
      (interaction P n m 0 T φ G false S tape start).outputs ++ frame::remaining)
    (certified : ValidDecompositionTrace C φ n m pieces (frame::remaining)) :
    let ch := interaction P n m 0 T φ G false S tape start
    (∃ ticks, ch.outputs.length < ((onlineStep P n m 0 T φ G false S tape)^[ticks] ch).outputs.length) ∧
    ∀ ticks, let v := (onlineStep P n m 0 T φ G false S tape)^[ticks] ch
      v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      frame = ⟨v.G,readOutput v.machine,v.work+1⟩ ∧
      ∃ edits next, decodeEdits (readOutput v.machine).length (readOutput v.machine) = some edits ∧
        applyPieceEdits pieces edits = some next ∧ ValidDecomposition C φ n m v.G next ∧
        ValidDecompositionTrace C φ n m next remaining := by
  let run := onlineStep P n m 0 T φ G false S tape
  let ch := interaction P n m 0 T φ G false S tape start
  have longer : ch.outputs.length < (interaction P n m 0 T φ G false S tape finish).outputs.length := by
    change (interaction P n m 0 T φ G false S tape start).outputs.length < _
    rw [trail,List.length_append,List.length_cons]
    omega
  have earlier : start ≤ finish := by
    by_contra! later
    exact (not_le_of_gt longer) (List.IsPrefix.length_le (rootUpdate_interaction_outputs_prefix P n m 0 T φ G false S tape later.le))
  have join (j : ℕ) : run^[j] ch = interaction P n m 0 T φ G false S tape (j+start) := by
    simp only [ch,interaction,Function.iterate_add_apply,run]
  refine ⟨⟨finish-start,by rwa [join,Nat.sub_add_cancel earlier]⟩,?_⟩
  intro ticks
  let v := run^[ticks] ch
  change v.done = false → v.machine.halted = false →
    P[v.machine.pc]? = some .yield → v.outputs = ch.outputs → _
  intro vRunning vLive atYield noEarlier
  have inside : ticks+start < finish := by
    by_contra! late
    have «prefix» := List.IsPrefix.length_le (rootUpdate_interaction_outputs_prefix P n m 0 T φ G false S tape late)
    rw [← join] at «prefix»
    change _ ≤ v.outputs.length at «prefix»
    rw [noEarlier] at «prefix»
    exact (not_le_of_gt longer) «prefix»
  have «prefix» := rootUpdate_interaction_outputs_prefix P n m 0 T φ G false S tape (show ticks+1+start ≤ finish by omega)
  rw [← join,Function.iterate_succ_apply'] at «prefix»
  change (onlineStep P n m 0 T φ G false S tape v).outputs <+: _ at «prefix»
  rw [rootUpdate_onlineStep_yield_outputs P n m 0 T φ G false S tape v vRunning vLive atYield,
    noEarlier,trail] at «prefix»
  change ch.outputs ++ [⟨v.G,readOutput v.machine,v.work+1⟩] <+: ch.outputs ++ frame::remaining at «prefix»
  have snapshot : frame = ⟨v.G,readOutput v.machine,v.work+1⟩ := by
    have same := List.prefix_iff_getElem?.mp «prefix» ch.outputs.length (by simp)
    rw [← List.getElem?_eq_getElem] at same
    simpa [List.getElem?_append_right] using same
  refine ⟨snapshot,?_⟩
  rw [snapshot] at certified
  exact certified

theorem bernsteinCertified_update_edits
    (decomposer : OnlineProgram) (n m T : ℕ) (C φ : ℝ) (G : Graph)
    (strategy : Strategy) (tape : BucketTape) (start finish : ℕ)
    (pieces samplers : List PieceBatch) (frame : Snapshot) (remaining : List Snapshot)
    (related : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (trail : (interaction decomposer n m 0 T φ G false strategy tape finish).outputs =
      (interaction decomposer n m 0 T φ G false strategy tape start).outputs ++ frame::remaining)
    (certified : ValidDecompositionTrace C φ n m (pieces.map PieceBatch.checkpoint) (frame::remaining)) :
    let ch := interaction decomposer n m 0 T φ G false strategy tape start
    let run := onlineStep decomposer n m 0 T φ G false strategy tape
    (∃ ticks, ch.outputs.length < (run^[ticks] ch).outputs.length) ∧
    ∀ ticks, let v := run^[ticks] ch
      v.done = false → v.machine.halted = false → decomposer[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      frame = ⟨v.G,readOutput v.machine,v.work+1⟩ ∧
      ∃ edits, decodeEdits (readOutput v.machine).length (readOutput v.machine) = some edits ∧
        applyPieceEdits (samplers.map PieceBatch.checkpoint) edits =
          some ((edits.foldl advancePieceBatches samplers).map PieceBatch.checkpoint) ∧
        ValidDecomposition C φ n m v.G ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) ∧
        ValidDecompositionTrace C φ n m ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) remaining ∧
        List.Forall₂ SamplerMatchesPiece (edits.foldl advancePieceBatches pieces) (edits.foldl advancePieceBatches samplers) := by
  obtain ⟨more,identifies⟩ :=
    scheduler_decomposer_next_frame decomposer n m T C φ G strategy tape start finish
      (pieces.map PieceBatch.checkpoint) frame remaining trail certified
  refine ⟨more,?_⟩
  dsimp only
  intro ticks running live yield outputs
  obtain ⟨identified,edits,next,decode,applied,decomp,trace⟩ := identifies ticks running live yield outputs
  have equality := rootUpdate_checkpoints_of_grouped_edits applied
  exact ⟨identified,edits,decode,SamplerMatchesPiece.valid_edits related edits applied,equality.symm ▸ decomp,
    equality.symm ▸ trace,SamplerMatchesPiece.fold_advance related edits⟩

private theorem schedulerRoot_to_prepass (lead tail decomposer callbackPre callbackPost : OnlineProgram)
    (regs : List (Bool × ℕ)) (callback scan slots n m T : ℕ)
    (ε φ : ℝ) (G : Graph) (S rootStrategy : Strategy) (ω rootTape : BucketTape) (s ch : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (batches : List PieceBatch)
    (ledger : SchedulerLiveLedger regs batches s.machine)
    (layout : compiledSchedulerChild lead callback decomposer tail =
      callbackPre ++ schedulerDecompositionCallback callbackPre.length scan regs ++ callbackPost)
    (address : callbackPre.length = callback)
    (pc : s.machine.pc = schedulerChildEntry lead.length decomposer ch.machine.pc)
    (view : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine n m φ G ch.message) (readyLog : ChildLogConfigured s.machine)
    (running : s.done = false) (root : s.machine.nr 1 = 1) (rootFits : 1 < 2^s.machine.nr 2)
    (current : ch.G = s.G)
    (stream : tapes (schedulerActiveSlot slots s) = fun i => rootTape (ch.history.2.2.length+i))
    (more : ∃ i, ch.outputs.length <
      ((onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch).outputs.length)
    (decode : ∀ i, let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch
      v.done = false → v.machine.halted = false → decomposer[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      ∃ edits, decodeEdits (readOutput v.machine).length (readOutput v.machine) = some edits)
    (supported : ∀ i, let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch
      v.done = false → v.machine.halted = false → decomposer[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      RegistersSupported regs (pausedYield decomposer n m 0 T φ G false rootTape v).machine)
    (space : 3*s.machine.nm 0 < metadataHead s.machine) (rootMetadata : metadataHead s.machine+9 ≤ s.machine.nr 56)
    (childMetadata : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56)
    (emptyMarks : ∀ key, s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key) = 0) :
    let P := compiledSchedulerChild lead callback decomposer tail
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ k ticks, ∃ edits,
      let before := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[k] ch
      let paused := pausedYield decomposer n m 0 T φ G false rootTape before
      let frame := readOutput paused.machine
      let t := (routed^[ticks] (s,tapes)).1
      ticks ≤ k*(4*s.machine.nr 2+18)+2+(regs.length*(4*s.machine.nr 2+11)+24+(2*(4*s.machine.nr 2+6)+8)+3) ∧
      t.outputs = s.outputs ∧ t.G = s.G ∧ t.work = s.work+ticks ∧
      paused.outputs = ch.outputs ++ [⟨s.G,frame,before.work+1⟩] ∧
      StoredChild regs t.machine paused.machine ∧
      before.done = false ∧ before.machine.halted = false ∧ decomposer[before.machine.pc]? = some .yield ∧
      decodeEdits frame.length frame = some edits ∧
      (∃ ready : SchedulerPassInvariant regs scan paused.machine.pc (s.machine.nr 2) 1 (s.machine.nr 56) frame
        ⟨frameRecordCount edits,(fun _ => 0),batches⟩ edits t,
          ready.pieces.paused = ledger.paused ∧ ready.pieces.slot = ledger.slot) ∧
      (routed^[ticks] (s,tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots s) (fun i => rootTape (before.history.2.2.length+i)) ∧
      (∀ j : Fin 9, t.machine.nm (metadataHead s.machine+j.val) =
        if j.val = 8 then schedulerChildEntry lead.length decomposer (before.machine.pc+1)
        else s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
      (∀ i < s.machine.nr 56, i < metadataHead s.machine ∨ metadataHead s.machine+9 ≤ i →
        t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
      (∀ j, j ∈ ([38,41,57,58,59,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
      t.machine.nr 61 = 2*2^s.machine.nr 2 ∧
      (∀ ctx < 2^s.machine.nr 2, 2 ≤ ctx → ∀ i,
        contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
        contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
      (∀ full seen, unreadActivationTapes full seen = tapes →
        let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
        let slot := schedulerActiveSlot slots s
        counter^[ticks] (s,seen) = (t,Function.update seen slot
          (seen slot+(paused.history.2.2.length-ch.history.2.2.length)))) ∧
      Nonempty (SchedulerRootVisit (fun i => ((routed^[i]) (s,tapes)).1) 0 callback lead.length
        (schedulerChildEntry lead.length decomposer decomposer.length) 1 ticks regs paused.machine.pc) ∧
      t.machine.rr 62 = s.machine.rr 62 := by
  let P := compiledSchedulerChild lead callback decomposer tail
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
    (fun q => popActivationTape (schedulerActiveSlot slots q))
  let virtual := onlineStep decomposer n m 0 T φ G false rootStrategy rootTape
  obtain ⟨k,activationTicks,cost,stores,hit⟩ :=
    scheduler_routed_activation slots lead tail decomposer callback n m T n m T ε φ G G false S rootStrategy
      s ch tapes rootTape pc view inputs (by rwa [root]) readyLog running stream more
  let v := virtual^[k] ch
  let paused := pausedYield decomposer n m 0 T φ G false rootTape v
  let u := ((routed^[activationTicks]) (s,tapes)).1
  let unread := ((routed^[activationTicks]) (s,tapes)).2
  obtain ⟨arrived,resume,clock,outputs,graph,_,_,_,snapshot,machine,frame,_,_,_,vRunning,vLive,fetch,
    prior,vWork,uRunning,uLive,endTapes,countNative,nativeWindow,_⟩ := hit
  have vRuns : v.done = false := vRunning
  have vLives : v.machine.halted = false := vLive
  have vFetch : decomposer[v.machine.pc]? = some .yield := fetch
  have pause : paused.machine = {v.machine with pc := v.machine.pc+1} := by
    simp [paused,pausedYield,onlineStep,vRuns,vLives,vFetch,deliver_empty_message]
  have liveGraph : v.G = s.G := (onlineRun_same_outputs_graph ch k prior).trans current
  have viewNow : readOutput (activeChildState u.machine (v.machine.pc+1)) = readOutput paused.machine :=
    congrArg readOutput machine
  obtain ⟨edits,decoded⟩ := decode k vRunning vLive fetch prior
  have decodedPause : decodeEdits (readOutput paused.machine).length (readOutput paused.machine) = some edits := by
    simpa [pause,readOutput] using decoded
  have count : frameRecordCount edits = (readOutput paused.machine).length := rootUpdate_pieceEditRecords_sum_of_decode decodedPause
  have uBits : u.machine.nr 2 = s.machine.nr 2 := frame.control 2 (by decide)
  have uFloor : u.machine.nr 56 = s.machine.nr 56 := frame.control 56 (by decide)
  have uSlot : u.machine.nr 1 = s.machine.nr 1 := frame.control 1 (by decide)
  have uMeta : u.machine.nr 57 = s.machine.nr 57 := frame.control 57 (by decide)
  have uNext : u.machine.nr 59 = s.machine.nr 59 := frame.control 59 (by decide)
  have uHead : metadataHead u.machine = metadataHead s.machine := by rw [metadataHead,metadataHead,uMeta,uSlot]
  have callback_run := schedulerDecompositionCallback_ready callbackPre callbackPost regs scan (v.machine.pc+1) n m T ε G S ω u
    (arrived.trans address.symm) uLive uRunning (by rwa [uSlot,uBits,root])
    (by rw [machine]; exact supported k vRunning vLive fetch prior) (by rwa [uHead,uFloor])
  dsimp only at callback_run
  rw [← layout,uBits] at callback_run
  let adminTicks := regs.length*(4*s.machine.nr 2+11)+24+(2*(4*s.machine.nr 2+6)+8)+3
  let t := (onlineStep P n m 0 T ε G false S ω)^[adminTicks] u
  obtain ⟨status,tPC,tLive,stored,tCount,tCursor,tStride,rootStride,tSlot,tBits,tFloor,low,coord,keep,savedMeta,images,callbackStrength⟩ := callback_run
  have tStatus : t = {u with machine := t.machine, work := u.work+adminTicks} := status
  have sameHistory : t.history.2.2 = u.history.2.2 := by
    have same := congrArg (fun q : InteractionState => q.history.2.2) tStatus
    exact same
  have clean := schedulerRouted_of_no_draw slots P n m T ε G S u unread ω adminTicks sameHistory
  have run : routed^[adminTicks+activationTicks] (s,tapes) = (t,unread) := by
    rw [Function.iterate_add_apply routed adminTicks activationTicks]
    exact clean
  have roots : t.machine.nr 1 = 1 := tSlot.trans (uSlot.trans root)
  have tWidth : t.machine.nr 2 = s.machine.nr 2 := tBits
  have tOffset : t.machine.nr 56 = s.machine.nr 56 := tFloor.trans uFloor
  have tMeta : t.machine.nr 57 = s.machine.nr 57 := (keep 57 (by decide)).trans uMeta
  have tNext : t.machine.nr 59 = s.machine.nr 59 := (keep 59 (by decide)).trans uNext
  have outside (i : ℕ) (allowed : ∀ k, i ≠ 8*k+5) :
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i := by
    have later := (coord i (by rw [uSlot,root]; decide) allowed).1
    rw [uFloor] at later
    exact later.trans (frame.privateCell 0 (by positivity) (by rw [root]; decide) i (Or.inr allowed)).1
  have output : readOutput t.machine = readOutput s.machine := by
    have unchanged (i : ℕ) (hi : i ≤ 3*s.machine.nm 0) : t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i := by
      have below : i < s.machine.nr 56 := by omega
      have middle := low i (by rwa [uFloor]) (Or.inl (by rw [uHead]; omega))
      exact ⟨middle.1.trans (frame.natCell i below),middle.2.trans (frame.realCell i below)⟩
    simp only [readOutput,(unchanged 0 (by omega)).1]
    apply List.map_congr_left
    intro i hm
    have bound := List.mem_range.mp hm
    rw [(unchanged (3*i+1) (by omega)).1,(unchanged (3*i+2) (by omega)).1,
      (unchanged (3*i+3) (by omega)).1,(unchanged i (by omega)).2]
  have otherBanks (ctx : ℕ) (small : ctx < 2^s.machine.nr 2) (positive : 2 ≤ ctx) (i : ℕ) :
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i := by
    have other : ctx ≠ s.machine.nr 1 := by rw [root]; omega
    have prior := frame.privateCell ctx small other i (Or.inl (by omega))
    have later := images ctx small (by rwa [uSlot]) (by omega) i
    rw [uFloor] at later
    exact ⟨later.1.trans prior.1,later.2.trans prior.2⟩
  let finalLedger : SchedulerLiveLedger regs batches t.machine := ledger.after_root tWidth tOffset tMeta tNext output outside otherBanks
    (by
      intro b hb j
      let index := metadataHead (atContext s.machine (ledger.slot b.start.key))+j.val
      have inside : index < s.machine.nr 56 := by have := childMetadata b hb; have := j.isLt; omega
      have separate : metadataHead u.machine+9 ≤ index := by
        have positive := (ledger.allocated b hb).1
        rw [uHead]
        simp [index,metadataHead,atContext,root]
        omega
      exact (low index (by rwa [uFloor]) (Or.inr separate)).1.trans (frame.natCell index inside))
  have clone : StoredChild regs t.machine paused.machine := by
    rw [← machine]
    exact stored
  have outAt : readOutput (activeChildState u.machine v.machine.pc) = readOutput paused.machine :=
    (show readOutput (activeChildState u.machine v.machine.pc) = readOutput (activeChildState u.machine (v.machine.pc+1)) from rfl).trans viewNow
  refine ⟨k,adminTicks+activationTicks,edits,?_⟩
  dsimp only
  rw [run]
  dsimp only
  refine ⟨by dsimp [adminTicks]; omega,?_,?_,?_,?_,clone,
    vRunning,vLive,fetch,?_,?_,endTapes,?_,?_,?_,rootStride,otherBanks,?_,?_,?_⟩
  · exact (congrArg InteractionState.outputs tStatus).trans outputs
  · exact (congrArg InteractionState.G tStatus).trans graph
  · have elapsed : t.work = u.work+adminTicks := congrArg InteractionState.work tStatus
    rw [elapsed,clock]
    omega
  · change paused.outputs = ch.outputs ++ [⟨s.G,readOutput paused.machine,v.work+1⟩]
    rw [← liveGraph,← outAt]
    exact snapshot
  · exact decodedPause
  · have frameOutput : readOutput (activeChildState t.machine paused.machine.pc) = readOutput paused.machine := by
      exact clone.readOutput
    refine ⟨SchedulerPassInvariant.mk
      ⟨tPC,tLive,(congrArg InteractionState.done tStatus).trans uRunning,frameOutput,roots,tWidth,tOffset,
        tStride,?_,?_,?_⟩ rfl ?_ finalLedger,show finalLedger.paused = ledger.paused from rfl,show finalLedger.slot = ledger.slot from rfl⟩
    · rw [tCount,viewNow,count]
    · rw [count,Nat.sub_self]
      simpa only [physicalChildCell,tWidth,tOffset,roots,uBits,uFloor,uSlot,root] using tCursor
    · exact ⟨(readOutput paused.machine).length,by rwa [count,Nat.sub_self,List.drop_zero]⟩
    · intro key
      exact (show t.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key) = _ by
        simpa only [frameRemovalAddress,contextBankView,Nat.add_assoc] using
          outside (8*key+7) (by intro k bad; omega)).trans (emptyMarks key)
  · intro j
    rw [← uHead,savedMeta]
    by_cases saved : j.val = 8
    · have index : j = 8 := Fin.ext (by simpa using saved)
      subst j
      simpa [childMetadataRegisters] using resume
    · rw [if_neg saved]
      apply frame.control
      fin_cases j <;> (try decide) <;> contradiction
  · intro i small other
    have unchanged := low i (by rwa [uFloor]) (by rwa [uHead])
    exact ⟨unchanged.1.trans (frame.natCell i small),unchanged.2.trans (frame.realCell i small)⟩
  · intro j available
    exact (keep j available).trans (frame.control j (by simp only [List.mem_cons,List.not_mem_nil,or_false] at available; omega))
  · intro full seen agrees
    rw [Function.iterate_add_apply, countNative full seen agrees]
    rw [(pausedYield_visible_frame (n := n) (m := m) (b := 0) (T := T) (ε := φ) (G := G)
      (dec := false) (ω := rootTape) vRunning vLive fetch).2.2.2.2]
    exact schedulerCounter_of_no_draw slots P n m T ε G S u full _ ω adminTicks sameHistory
  · refine ⟨⟨⟨activationTicks,by omega,by omega,arrived,uSlot.trans root,
        fun i _ hi => nativeWindow i hi⟩,root,uLive,uRunning,?_,?_,?_,?_⟩⟩
    · change u.machine.nr 1 < 2^u.machine.nr 2
      rwa [uSlot,uBits,root]
    · change RegistersSupported regs (activeChildState u.machine paused.machine.pc)
      rw [show paused.machine.pc = v.machine.pc+1 from congrArg (fun q : ArithmeticState => q.pc) pause,
        machine]
      exact supported k vRunning vLive fetch prior
    · change metadataHead u.machine+9 ≤ u.machine.nr 56
      rwa [uHead,uFloor]
    · change regs.length*(4*u.machine.nr 2+11)+24+(2*(4*u.machine.nr 2+6)+8)+3+activationTicks = adminTicks+activationTicks
      rw [uBits]
  · exact callbackStrength.trans
      (bernsteinNative_strength lead tail decomposer callback slots n m T activationTicks ε G S s tapes nativeWindow)

/-- Resume the decomposer after an accepted unit update and reopen the
next frame's prepass. The public yield has already happened. -/
private theorem schedulerRoot_resume_to_prepass (lead tail decomposer callbackPre callbackPost pre post resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (before after : List ℕ) (callback scan slots n m T : ℕ)
    (ε φ : ℝ) (G : Graph) (S rootStrategy : Strategy) (ω rootTape : BucketTape) (s ch : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (batches : List PieceBatch)
    (ledger : SchedulerLiveLedger regs batches s.machine)
    (park : compiledSchedulerChild lead callback decomposer tail =
      callbackPre ++ schedulerDecompositionCallback callbackPre.length scan regs ++ callbackPost)
    (callbackAt : callbackPre.length = callback)
    (publish : compiledSchedulerChild lead callback decomposer tail = pre ++ schedulerPublishCode pre.length resumePre.length regs ++ post)
    (resume : compiledSchedulerChild lead callback decomposer tail = resumePre ++
      (resumeDispatchCode resumePre.length (before++schedulerChildEntry lead.length decomposer ch.machine.pc::after)).map .core ++ resumePost)
    (ordered : ∀ p ∈ before, p < schedulerChildEntry lead.length decomposer ch.machine.pc)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1)
    (childMessage : ch.message = s.message) (childGraph : ch.G = s.G)
    (stored : StoredChild regs (atContext s.machine 1) ch.machine)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (buffers : ArithmeticState)
    {old : EncodedUpdate} (input : ChildInputArrays buffers n m φ G old)
    (savedMetadata : ∀ j : Fin 9, s.machine.nm (metadataHead (atContext s.machine 1)+j.val) =
      buffers.nr (childMetadataRegisters[j.val]'j.isLt))
    (savedPC : buffers.nr 54 = schedulerChildEntry lead.length decomposer ch.machine.pc)
    (bufferFloor : buffers.nr 56 = s.machine.nr 56) (nat : buffers.nm = s.machine.nm) (real : buffers.rm = s.machine.rm)
    (separateN : buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19) (separateR : buffers.nr 18+buffers.nr 22 ≤ buffers.nr 20)
    (roomN : buffers.nr 19+4 ≤ buffers.nr 56) (roomR : buffers.nr 20+1 ≤ buffers.nr 56)
    (safeN : 3*s.machine.nm 0 < buffers.nr 19) (safeR : s.machine.nm 0 < buffers.nr 20)
    (fits : 1 < 2^s.machine.nr 2) (slotsFit : 1 ≤ slots)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (stream : tapes ⟨1,by omega⟩ = fun i => rootTape (ch.history.2.2.length+i))
    (more : ∃ i, ch.outputs.length < ((onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch).outputs.length)
    (decode : ∀ i, let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch
      v.done = false → v.machine.halted = false → decomposer[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      ∃ edits, decodeEdits (readOutput v.machine).length (readOutput v.machine) = some edits)
    (parkSupported : ∀ i, let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch
      v.done = false → v.machine.halted = false → decomposer[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      RegistersSupported regs (pausedYield decomposer n m 0 T φ G false rootTape v).machine)
    (rootSpace : 3*s.machine.nm 0 < metadataHead (atContext s.machine 1))
    (rootMetadata : metadataHead (atContext s.machine 1)+9 ≤ s.machine.nr 56)
    (afterMetadata : ∀ j, 17 ≤ j → j ≤ 20 → metadataHead (atContext s.machine 1)+9 ≤ buffers.nr j)
    (childMetadata : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ buffers.nr 19 ∧
      metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56)
    (marks : ∀ key, s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key) = 0) :
    let P := compiledSchedulerChild lead callback decomposer tail
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ (k ticks : ℕ) (edits : List PieceEdit),
      let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[k] ch
      let paused := pausedYield decomposer n m 0 T φ G false rootTape v
      let frame := readOutput paused.machine
      let t := (routed^[ticks] (s,tapes)).1
      ticks ≤ (2*before.length+3)+(3+((if add then 41 else 24)+
        (24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1))))+
        (k*(4*s.machine.nr 2+18)+2+(regs.length*(4*s.machine.nr 2+11)+24+(2*(4*s.machine.nr 2+6)+8)+3)) ∧
      t.outputs = s.outputs ∧ t.G = s.G ∧ t.work = s.work+ticks ∧
      paused.outputs = ch.outputs ++ [⟨s.G,frame,v.work+1⟩] ∧ StoredChild regs t.machine paused.machine ∧
      v.done = false ∧ v.machine.halted = false ∧ decomposer[v.machine.pc]? = some .yield ∧
        v.outputs = ch.outputs ∧ decodeEdits frame.length frame = some edits ∧
      (∃ ready : SchedulerPassInvariant regs scan paused.machine.pc (s.machine.nr 2) 1 (s.machine.nr 56) frame
        ⟨frameRecordCount edits,(fun _ => 0),batches⟩ edits t,
          ready.pieces.paused = ledger.paused ∧ ready.pieces.slot = ledger.slot) ∧
      (routed^[ticks] (s,tapes)).2 = Function.update tapes ⟨1,by omega⟩ (fun i => rootTape (v.history.2.2.length+i)) ∧
      (∀ j, j ∈ ([38,41,57,58,59,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
      t.machine.nr 61 = 2*2^s.machine.nr 2 ∧
      (∀ i < s.machine.nr 56,
        (i < metadataHead (atContext s.machine 1) ∨ metadataHead (atContext s.machine 1)+9 ≤ i) →
        (i < buffers.nr 19 ∨ buffers.nr 19+4 ≤ i) → i ≠ buffers.nr 20 →
        t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
      (∀ ctx < 2^s.machine.nr 2, 2 ≤ ctx → ∀ i,
        contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
        contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
      (∀ full seen, unreadActivationTapes full seen = tapes →
        let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
        let slot : Fin (slots+1) := ⟨1,by omega⟩
        counter^[ticks] (s,seen) = (t,Function.update seen slot
          (seen slot+(paused.history.2.2.length-ch.history.2.2.length)))) ∧
      ∃ nextBuffer : ArithmeticState,
        nextBuffer.nm = t.machine.nm ∧ nextBuffer.rm = t.machine.rm ∧ nextBuffer.nr 56 = t.machine.nr 56 ∧
        nextBuffer.nr 54 = schedulerChildEntry lead.length decomposer paused.machine.pc ∧
        (∀ j, 17 ≤ j → j ≤ 22 → nextBuffer.nr j = buffers.nr j) ∧
        ChildInputArrays nextBuffer n m φ G s.message ∧
        (∀ j : Fin 9, t.machine.nm (metadataHead (atContext t.machine 1)+j.val) =
          nextBuffer.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
        Nonempty (SchedulerRootVisit (fun i => ((routed^[i]) (s,tapes)).1)
          ((2*before.length+3)+(3+((if add then 41 else 24)+(24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))))
          callback lead.length (schedulerChildEntry lead.length decomposer decomposer.length) 1 ticks regs paused.machine.pc) ∧
        t.machine.rr 62 = s.machine.rr 62 := by
  let P := compiledSchedulerChild lead callback decomposer tail
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun q => popActivationTape (schedulerActiveSlot slots q))
  let start := (2*before.length+3)+(3+((if add then 41 else 24)+
    (24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1))))
  let q := (onlineStep P n m 0 T ε G false S ω)^[start] s
  obtain ⟨status,_,mounted,view,arrays,log,root,_,control,natural,realBank,bases,_,_,_,_,_,_,_,mountStrength⟩ :=
    schedulerPublish_resumeRoot P pre post resumePre resumePost before after (schedulerChildEntry lead.length decomposer ch.machine.pc)
      n m T regs ε φ G S ω s ch.machine publish resume ordered pc live running add id u v message stored supported buffers
      input savedMetadata savedPC bufferFloor nat real separateN separateR roomN roomR fits logBase logStride
  have qStatus : q = {s with machine := q.machine, work := s.work+start} := status
  have qRoot : q.machine.nr 1 = 1 := root
  have qCount : q.machine.nm 0 = s.machine.nm 0 := natural 0 (Or.inl (by omega))
  have table (i : ℕ) (hi : s.machine.nr 56 ≤ i) : q.machine.nm i = s.machine.nm i ∧ q.machine.rm i = s.machine.rm i :=
    ⟨natural i (Or.inr (by omega)),realBank i (by omega)⟩
  have width : q.machine.nr 2 = s.machine.nr 2 := control 2 (by decide)
  have floor : q.machine.nr 56 = s.machine.nr 56 := control 56 (by decide)
  have metadataReg : q.machine.nr 57 = s.machine.nr 57 := control 57 (by decide)
  have shape : readOutput q.machine = readOutput s.machine := by
    simp only [readOutput,qCount]
    apply List.map_congr_left
    intro i hi
    have bound := List.mem_range.mp hi
    rw [natural (3*i+1) (Or.inl (by omega)),natural (3*i+2) (Or.inl (by omega)),natural (3*i+3) (Or.inl (by omega)),
      realBank i (by omega)]
  let mountedLedger : SchedulerLiveLedger regs batches q.machine := ledger.after_root width floor metadataReg (control 59 (by decide)) shape
    (fun i _ => (table _ ((Nat.le_add_right _ _).trans (rootUpdate_le_contextAddress _ _ _))).1)
    (fun _ _ _ _ => table _ ((Nat.le_add_right _ _).trans (rootUpdate_le_contextAddress _ _ _)))
    (fun b hb j => natural _ (Or.inl (by have := (childMetadata b hb).1; have := j.isLt; omega)))
  have head : metadataHead q.machine = metadataHead (atContext s.machine 1) := by
    simp [metadataHead,qRoot,metadataReg,atContext]
  have slot : schedulerActiveSlot slots q = ⟨1,by omega⟩ := by
    simp [schedulerActiveSlot,qRoot,show 0 < slots by omega]
  have qGraph : q.G = s.G := by
    have same := congrArg InteractionState.G qStatus
    exact same
  have qMessage : q.message = s.message := by
    have same := congrArg InteractionState.message qStatus
    exact same
  have qOutputs : q.outputs = s.outputs := by
    have same := congrArg InteractionState.outputs qStatus
    exact same
  have qWork : q.work = s.work+start := congrArg InteractionState.work qStatus
  have qRunning : q.done = false := (congrArg InteractionState.done qStatus).trans running
  obtain ⟨k,ticks,edits,transition⟩ := schedulerRoot_to_prepass lead tail decomposer callbackPre callbackPost regs callback scan
    slots n m T ε φ G S rootStrategy ω rootTape q ch tapes batches mountedLedger park callbackAt mounted view.symm
    (by rwa [qMessage,← childMessage] at arrays) log qRunning qRoot
    (by rwa [width]) (childGraph.trans qGraph.symm) (by rwa [slot]) more decode parkSupported
    (by rwa [head,qCount]) (by rwa [head,floor])
    (fun b hb => by
      change q.machine.nr 57 + 9 * ledger.slot b.start.key + 9 ≤ q.machine.nr 56
      rw [metadataReg,floor]
      exact (childMetadata b hb).2)
    (fun key => by
      rw [width,floor]
      have above : s.machine.nr 56 ≤ frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key := by
        unfold frameRemovalAddress
        exact rootUpdate_ledger_address_outside_io (by omega)
      exact (table _ above).1.trans (marks key))
  have noHistory : q.history.2.2 = s.history.2.2 := by
    have same := congrArg (fun x : InteractionState => x.history.2.2) status
    exact same
  have lift : routed^[start] (s,tapes) = (q,tapes) :=
    schedulerRouted_of_no_draw slots P n m T ε G S s tapes ω start noHistory
  refine ⟨k,ticks+start,edits,?_⟩
  dsimp only
  change _ ∧ (routed^[ticks+start] (s,tapes)).1.outputs = _ ∧ _
  rw [Function.iterate_add_apply routed ticks start,lift]
  dsimp only at transition
  obtain ⟨cost,outputs,graph,work,snapshot,child,vRunning,vLive,fetch,decoded,ready,unread,savedMeta,low,keep,rootStride,banks,countRoot,nativeVisit,nativeStrength⟩ := transition
  let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[k] ch
  let paused := pausedYield decomposer n m 0 T φ G false rootTape v
  let t := (routed^[ticks] (q,tapes)).1
  refine ⟨?_,outputs.trans qOutputs,graph.trans qGraph,?_,?_,child,
    vRunning,vLive,fetch,?_,decoded,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [width] at cost
    omega
  · change t.work = s.work+(ticks+start)
    have updated : t.work = q.work+ticks := work
    rw [updated,qWork]
    omega
  · simpa only [qGraph] using snapshot
  · have visible := pausedYield_visible_frame (ω := rootTape) (b := 0) (T := T) (n := n) (m := m)
      (ε := φ) (G := G) (dec := false) vRunning vLive fetch
    have counts := congrArg List.length (visible.1.symm.trans snapshot)
    simp only [List.length_append,List.length_singleton] at counts
    let step := onlineStep decomposer n m 0 T φ G false rootStrategy rootTape
    have earlier (i : ℕ) : ch.outputs <+: (step^[i] ch).outputs := by
      induction i with
      | zero => exact List.prefix_rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (rootUpdate_onlineStep_outputs_prefix decomposer n m 0 T φ G false rootStrategy rootTape _)
    have lengths : v.outputs.length+1 = ch.outputs.length+1 := counts
    exact ((earlier k).eq_of_length_le (show v.outputs.length ≤ ch.outputs.length by omega)).symm
  · change ∃ here : SchedulerPassInvariant regs scan paused.machine.pc (s.machine.nr 2) 1 (s.machine.nr 56)
        (readOutput paused.machine) ⟨frameRecordCount edits,(fun _ => 0),batches⟩ edits t,
      here.pieces.paused = ledger.paused ∧ here.pieces.slot = ledger.slot
    rw [← width,← floor]
    exact ready
  · simpa only [slot] using unread
  · intro j held
    exact (keep j held).trans (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at held
      rcases held with rfl|rfl|rfl|rfl|rfl|rfl <;> exact control _ (by decide))
  · rwa [width] at rootStride
  · intro i below descriptor outsideUpdate outsideReal
    have same := low i (by rwa [floor]) (by rwa [head])
    exact ⟨same.1.trans (natural i outsideUpdate),same.2.trans (realBank i outsideReal)⟩
  · intro ctx fits positive i
    have fromMounted := banks ctx (by rwa [width]) positive i
    rw [floor,width] at fromMounted
    have original := table (contextAddress (s.machine.nr 2) ctx (s.machine.nr 56+i))
      ((Nat.le_add_right _ _).trans (rootUpdate_le_contextAddress _ _ _))
    exact ⟨fromMounted.1.trans original.1,fromMounted.2.trans original.2⟩
  · intro full seen agrees
    rw [Function.iterate_add_apply,
      schedulerCounter_of_no_draw slots P n m T ε G S s full seen ω start noHistory]
    simpa only [slot] using countRoot full seen agrees
  · let savedPC := schedulerChildEntry lead.length decomposer (v.machine.pc+1)
    let nextBuffer := {q.machine with nm := t.machine.nm,rm := t.machine.rm,nr := Function.update q.machine.nr 54 savedPC}
    obtain ⟨here,_,_⟩ := ready
    have vRuns : v.done = false := vRunning
    have vLives : v.machine.halted = false := vLive
    have vFetch : decomposer[v.machine.pc]? = some .yield := fetch
    have code : paused.machine.pc = v.machine.pc+1 := by
      simp [paused,pausedYield,onlineStep,vRuns,vLives,vFetch,deliver_empty_message]
    refine ⟨nextBuffer,rfl,rfl,?_,?_,?_,?_,?_,?_,nativeStrength.trans mountStrength⟩
    · exact (show t.machine.nr 56 = q.machine.nr 56 from here.cursor.offset).symm
    · change savedPC = schedulerChildEntry lead.length decomposer paused.machine.pc
      rw [code]
    · intro j lower upper
      simpa [nextBuffer,Function.update_of_ne (by omega : j ≠ 54)] using bases j lower upper
    · have source : ChildInputArrays q.machine n m φ G q.message := arrays
      rw [← qMessage]
      apply source.preserve_ranges
      · intro i hi
        simp [nextBuffer,Function.update_of_ne (by omega : i ≠ 54)]
      · simp [nextBuffer]
      · intro j lower upper i base hi
        have regEq : q.machine.nr j = buffers.nr j := bases j lower (by omega)
        have bound : buffers.nr j ≤ i := by rw [← regEq]; exact base
        have safe := (afterMetadata j lower upper).trans bound
        exact (low i hi (Or.inr (by rw [head]; exact safe))).1
      · intro j lower upper i base hi
        have regEq : q.machine.nr j = buffers.nr j := bases j lower (by omega)
        have bound : buffers.nr j ≤ i := by rw [← regEq]; exact base
        have safe := (afterMetadata j lower upper).trans bound
        exact (low i hi (Or.inr (by rw [head]; exact safe))).2
    · intro j
      have address : metadataHead (atContext t.machine 1) = metadataHead q.machine := by
        have kept : t.machine.nr 57 = q.machine.nr 57 := keep 57 (by decide)
        simp [metadataHead,atContext,kept,qRoot]
      rw [address,savedMeta]
      fin_cases j <;> simp [nextBuffer,childMetadataRegisters,savedPC] <;> rfl
    · obtain ⟨firstVisit⟩ := nativeVisit
      have shifts (i : ℕ) : routed^[i+start] (s,tapes) = routed^[i] (q,tapes) := by
        rw [Function.iterate_add_apply,lift]
      refine ⟨⟨⟨firstVisit.index+start,by change start ≤ _; omega,
        Nat.add_le_add_right firstVisit.beforeReturn start,by rw [shifts]; exact firstVisit.callbackPC,
        by rw [shifts]; exact firstVisit.callbackSlot,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩⟩
      · intro i started earlier
        let j := i-start
        have time : i = j+start := by dsimp [j]; omega
        rw [time,shifts]
        have limit := firstVisit.afterMount
        exact firstVisit.nativeWindow j (Nat.zero_le _) (by dsimp [j]; omega)
      · have shifted : routed^[start] (s,tapes) = (q,tapes) := lift
        change (routed^[start] (s,tapes)).1.machine.nr 1 = 1
        rw [shifted]
        exact root
      · rw [shifts]; exact firstVisit.callbackLive
      · rw [shifts]; exact firstVisit.callbackRunning
      · rw [shifts]; exact firstVisit.callbackFits
      · rw [shifts]; exact firstVisit.callbackSupported
      · rw [shifts]; exact firstVisit.callbackMetadata
      · let k := firstVisit.index
        change regs.length*(4*((routed^[k+start] (s,tapes)).1.machine.nr 2)+11)+24+
          (2*(4*((routed^[k+start] (s,tapes)).1.machine.nr 2)+6)+8)+3+(k+start) = ticks+start
        rw [shifts]
        have clock := firstVisit.callbackClock
        change regs.length*(4*((routed^[k] (q,tapes)).1.machine.nr 2)+11)+24+
          (2*(4*((routed^[k] (q,tapes)).1.machine.nr 2)+6)+8)+3+k = ticks at clock
        omega

private theorem bernsteinRootCallback_control
    {P pre post : OnlineProgram} {regs : List (Bool × ℕ)} {dispatch nativePC slots n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {q : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (ω : BucketTape)
    (layout : P = pre++schedulerDecompositionCallback pre.length dispatch regs++post)
    (pc : q.machine.pc = pre.length) (live : q.machine.halted = false) (running : q.done = false)
    (slotFits : q.machine.nr 1 < 2^q.machine.nr 2)
    (supported : RegistersSupported regs (activeChildState q.machine nativePC))
    (metadataRoom : metadataHead q.machine+9 ≤ q.machine.nr 56)
    (dispatchAfter : pre.length < dispatch) :
    let ticks := regs.length*(4*q.machine.nr 2+11)+24+(2*(4*q.machine.nr 2+6)+8)+3
    let raw := onlineStep P n m 0 T ε G false S ω
    let step := bernsteinRoutedStep slots P n m T ε G S
    (raw^[ticks] q).history.2.2 = q.history.2.2 ∧
    (∀ i < ticks,
      let current := (step^[i] (q,unread)).1
      pre.length ≤ current.machine.pc ∧
      current.machine.pc < pre.length+(schedulerDecompositionCallback pre.length dispatch regs).length ∧
      current ∉ schedulerDrawStates P ∧ (0 < i → pre.length < current.machine.pc)) := by
  let ticks := regs.length*(4*q.machine.nr 2+11)+24+(2*(4*q.machine.nr 2+6)+8)+3
  let code := schedulerDecompositionCallback pre.length dispatch regs
  let pad : OnlineProgram := List.replicate pre.length (.core .halt)
  let guarded := bernsteinGuardedBlock pre.length code
  have length : pad.length = pre.length := by simp [pad]
  have short := schedulerDecompositionCallback_ready pad [] regs dispatch nativePC n m T
    ε G S ω q (pc.trans length.symm) live running slotFits supported metadataRoom
  dsimp only at short
  rw [length,List.append_nil] at short
  obtain ⟨status,_,endLive,_⟩ := short
  have endRunning := (congrArg InteractionState.done status).trans running
  have guardedLayout : guarded = pad++code := by simp [guarded,pad,bernsteinGuardedBlock]
  have runningGuarded : ((onlineStep guarded n m 0 T ε G false S ω)^[ticks] q).done = false := by
    simpa only [guardedLayout,code] using endRunning
  have liveGuarded : ((onlineStep guarded n m 0 T ε G false S ω)^[ticks] q).machine.halted = false := by
    simpa only [guardedLayout,code] using endLive
  obtain ⟨agrees,inside⟩ := bernsteinGuardedBlock_transfer pre code post n m T ε G S ω q ticks
    runningGuarded liveGuarded
  rw [← layout] at agrees inside
  let raw := onlineStep P n m 0 T ε G false S ω
  have history : (raw^[ticks] q).history.2.2 = q.history.2.2 := by
    rw [show raw^[ticks] q = _ from agrees ticks le_rfl]
    have projected := congrArg (fun u : InteractionState => u.history.2.2) status
    exact projected
  have finalRunning : (raw^[ticks] q).done = false := by
    rw [show raw^[ticks] q = _ from agrees ticks le_rfl]
    exact runningGuarded
  have finalLive : (raw^[ticks] q).machine.halted = false := by
    rw [show raw^[ticks] q = _ from agrees ticks le_rfl]
    exact liveGuarded
  have staysPast := schedulerRun_window_past_entry (base := pre.length) (by
    intro i before
    obtain ⟨lower,upper⟩ := inside i before
    obtain ⟨op,fetch,targets⟩ := schedulerBlock_instruction layout (test := fun op => SchedulerTargetsAtLeast
        (pre.length+1) (.core op)) (by
      intro inst member
      obtain ⟨op,core,_⟩ := schedulerDecompositionCallback_keeps_slot _ _ _ inst member
      refine ⟨op,core,?_⟩
      rw [← core]
      exact schedulerDecompositionCallback_targets_after_entry pre.length dispatch regs dispatchAfter inst member)
      lower upper
    exact ⟨op,fetch,lower,targets⟩) finalRunning finalLive
  refine ⟨history,?_⟩
  intro i before
  have «prefix» := bernstein_no_draw_prefix P n m T ε G S ω q history i before.le
  have routed := schedulerRouted_of_no_draw slots P n m T ε G S q unread ω i «prefix»
  change (bernsteinRoutedStep slots P n m T ε G S)^[i] (q,unread) = _ at routed
  rw [routed]
  exact ⟨(inside i before).1,(inside i before).2,
    rootUpdate_noDraw_of_equal_count P n m 0 T ε G false S ω q ticks (congrArg List.length history) i before,
    fun positive => staysPast i positive before.le⟩

/-- The mounted-root counter already accounts for every native draw.
Compose it with the deterministic setup and callback phases. -/
private theorem BernsteinSlotObservation.after_root
    {P : OnlineProgram} {slots rootCallback childCallback resume n m T ticks time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    {root : Fin (slots+1)} {previous next : History}
    (run : BernsteinRootRunTrace P slots rootCallback childCallback resume n m T ticks
      ε G S full s unread root previous next)
    (parked : BernsteinSlotObservation P slots rootCallback childCallback resume n m T ε G S full root previous time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (ordinal : childYieldCount next = childYieldCount previous+1)
    (moreDraws : previous.2.2.length ≤ next.2.2.length)
    (transcript : ∀ i < next.2.2.length, full root i = replayTape next i) :
    BernsteinSlotObservation P slots rootCallback childCallback resume n m T ε G S full root next (ticks+time) := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  let monitor := bernsteinMonitorAt P slots rootCallback childCallback n m T ε G S full
  let afterTick := run.callbackTick+1
  let rest := ticks-afterTick
  let afterState := step^[afterTick] (s,unread)
  have atEvent := position.extend (ticks := run.callbackTick)
    (next := step^[run.callbackTick] (s,unread)) rfl
  have atReturn := position.extend (ticks := afterTick) (next := afterState) rfl
  have noEarly (i : ℕ) (before : i < run.callbackTick) :
      (step^[i] (s,unread)).1 ∉ schedulerPauseEvent rootCallback childCallback :=
    run.noOtherCallback i (before.trans run.callbackBeforeReturn) (Nat.ne_of_lt before)
  have beforeCount := congrFun (bernsteinMonitor_no_callbacks position noEarly) root
  have oldOrdinal : (monitor (run.callbackTick+time)).1.2 root = childYieldCount previous :=
    beforeCount.trans parked.ordinal
  have increment := bernsteinMonitor_callback_step (decomposition := rootCallback) (piece := childCallback)
    atEvent (Or.inl run.callbackPC) run.callbackSlot
  have callbackClock : afterTick+time = run.callbackTick+time+1 := by dsimp [afterTick]; omega
  have newOrdinal : (monitor (afterTick+time)).1.2 root = childYieldCount next := by
    rw [callbackClock]
    exact increment.trans ((congrArg (·+1) oldOrdinal).trans ordinal.symm)
  have shift (i : ℕ) : step^[i] afterState = step^[i+afterTick] (s,unread) := by
    rw [Function.iterate_add_apply]
  have noLater (i : ℕ) (bound : i < rest) :
      (step^[i] afterState).1 ∉ schedulerPauseEvent rootCallback childCallback := by
    rw [shift]
    exact run.noOtherCallback _ (by dsimp [rest,afterTick] at *; omega)
      (by dsimp [afterTick]; omega)
  have noDelivery (i : ℕ) (bound : i < rest) :
      (step^[i] afterState).1 ∉ schedulerLiveEntry slots resume root := by
    rw [shift]
    exact run.afterCallback _ (by dsimp [rest,afterTick] at *; omega) (by dsimp [afterTick]; omega)
  have fixed := congrFun (bernsteinMonitor_no_callbacks atReturn noLater) root
  have beforeTape := (bernsteinMonitor_reached (decomposition := rootCallback) (piece := childCallback)
    position.reached).2
  have exactCounter := bernsteinMonitor_advance_counter position (run.draws (monitor time).2 beforeTape)
  have counts : (monitor (ticks+time)).2 root = next.2.2.length := by
    have exactSlot := congrFun exactCounter root
    simpa only [monitor,Function.update_self,parked.draws,Nat.add_sub_of_le moreDraws] using exactSlot
  have complete : rest+(afterTick+time) = ticks+time := by
    change ticks-afterTick+(afterTick+time) = ticks+time
    rw [← Nat.add_assoc,Nat.sub_add_cancel (Nat.succ_le_of_lt run.callbackBeforeReturn)]
  have renewed := BernsteinSlotObservation.renew (parked := rest)
    (callback := run.callbackTick+time) (s := afterState.1) (unread := afterState.2)
    (slot := root) (history := next)
    (by rw [← callbackClock]; exact atReturn)
    (by change (monitor (run.callbackTick+time)).1.2 root < _; rw [oldOrdinal,ordinal]; omega)
    (by rw [← callbackClock]; exact fixed.trans newOrdinal)
    (by rw [← callbackClock,complete]; exact counts) transcript noDelivery
  rw [← callbackClock,complete] at renewed
  exact renewed

private theorem BernsteinPublicObservations.advance_root
    {P : OnlineProgram} {slots rootCallback childCallback resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    {root : Fin (slots+1)} {previous next : History}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {prior : SchedulerLiveLedger regs batches s.machine}
    (old : BernsteinPublicObservations P slots rootCallback childCallback resume n m T ε G S full
      s prior unread root previous)
    (run : BernsteinRootRunTrace P slots rootCallback childCallback resume n m T ticks
      ε G S full s unread root previous next)
    (rootSlot : root.val = 1)
    (returned : SchedulerLiveLedger regs batches
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine)
    (matching : ∀ b ∈ batches, returned.slot b.start.key = prior.slot b.start.key ∧
      returned.paused b.start.key = prior.paused b.start.key)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59 =
      s.machine.nr 59)
    (rootAllocated : 1 < s.machine.nr 59)
    (ordinal : childYieldCount next = childYieldCount previous+1)
    (moreDraws : previous.2.2.length ≤ next.2.2.length)
    (transcript : ∀ i < next.2.2.length, full root i = replayTape next i) :
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinPublicObservations P slots rootCallback childCallback resume n m T ε G S full
      t.1 returned t.2 root next := by
  obtain ⟨observed,parked⟩ := old
  obtain ⟨later,time⟩ := observed.private_step_at root returned
    (fun b member _ => ⟨b,member,(matching b member).1,congrArg InteractionState.history (matching b member).2⟩)
    (fun b member selected => by
      have bound := (returned.allocated b member).1
      rw [selected,rootSlot] at bound
      omega)
    allocation.symm.le (by rwa [rootSlot,allocation]) run.onlyRoot
  exact ⟨later,time.symm ▸ parked.after_root run observed.position ordinal moreDraws transcript⟩

/-- Administrative setup and return cannot touch an unused sampler slot.
Between them the compiled decomposer runs in the permanent root context.
Updating the absolute replay witness does not require the root run to be
draw-free. -/
private theorem BernsteinReplayReach.advance_root_visit
    {P : OnlineProgram} {slots pieceEntry n m T time ticks mount callback lo hi : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots pieceEntry n m T ε G S full time s unread)
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi 1 ticks)
    (rootContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = 1)
    (before : BernsteinQuiet P slots n m T ε G S (s,unread) mount [pieceEntry])
    (after : BernsteinQuiet P slots n m T ε G S
      ((bernsteinRoutedStep slots P n m T ε G S)^[visit.index] (s,unread))
      (ticks-visit.index) [pieceEntry])
    (allocation : s.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59)
    (rootAllocated : 1 < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59) :
    let endpoint := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinReplayReach P slots pieceEntry n m T ε G S full (ticks+time) endpoint.1 endpoint.2 := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  refine prior.advance (ticks := ticks) allocation ?_
  intro i within
  dsimp only
  intro hit
  by_cases early : i < mount
  · rcases hit with atEntry | draws
    · exact (before.avoid i early (by simp [atEntry])).elim
    · exact (before.no_draw i early draws).elim
  by_cases native : i < visit.index
  · rw [rootContext i (by omega) native]
    exact rootAllocated
  · have tailTime : i-visit.index < ticks-visit.index := by omega
    have join : step^[i] (s,unread) =
        step^[i-visit.index] (step^[visit.index] (s,unread)) := by
      conv_lhs => rw [show i = i-visit.index+visit.index by omega, Function.iterate_add_apply]
    change (step^[i] (s,unread)).1.machine.pc = pieceEntry ∨
      (step^[i] (s,unread)).1 ∈ schedulerDrawStates P at hit
    rw [join] at hit
    rcases hit with atEntry | draws
    · exact (after.avoid _ tailTime (List.mem_singleton.mpr atEntry)).elim
    · exact (after.no_draw _ tailTime draws).elim

private theorem bernsteinNativeRootUpdate {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (lead tail decomposer callbackPre callbackPost pre post resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (before after : List ℕ) (callback scan slots n m T : ℕ)
    (ε φ : ℝ) (G : Graph) (S strategy : Strategy) (ω tape : BucketTape)
    (s root : InteractionState) (unread : Fin (slots+1) → BucketTape) (rootSlot : 1 ≤ slots)
    (batches : List PieceBatch) (ledger : SchedulerLiveLedger regs batches s.machine)
    (cursor : BernsteinRootBuffers decomposer lead.length regs n m φ G s.machine root.machine)
    (source : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (park : compiledSchedulerChild lead callback decomposer tail =
      callbackPre++schedulerDecompositionCallback callbackPre.length scan regs++callbackPost)
    (callbackAt : callbackPre.length = callback)
    (publish : compiledSchedulerChild lead callback decomposer tail = pre++schedulerPublishCode pre.length resumePre.length regs++post)
    (resume : compiledSchedulerChild lead callback decomposer tail = resumePre++
      (resumeDispatchCode resumePre.length (before++schedulerChildEntry lead.length decomposer root.machine.pc::after)).map .core++resumePost)
    (ordered : ∀ p ∈ before, p < schedulerChildEntry lead.length decomposer root.machine.pc)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1)
    (rootGraph : (resumeYield n m 0 T false root s.message).G = s.G)
    (rootMessage : (resumeYield n m 0 T false root s.message).message = s.message)
    (supported : RegistersSupported regs (activeChildState s.machine 0))
    (safeN : 3*s.machine.nm 0 < cursor.buffer.nr 19) (safeR : s.machine.nm 0 < cursor.buffer.nr 20)
    (fits : 1 < 2^s.machine.nr 2)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (stream : unread ⟨1,by omega⟩ = fun i => tape (root.history.2.2.length+i))
    {C : ℝ} {pieces : List PieceBatch} (matched : List.Forall₂ SamplerMatchesPiece pieces batches)
    (B : ResourceBounds) (η : ℝ) (strength maxBirth limit : ℕ)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ledger unread authority)
    (banks : BernsteinReplayMemory false limit s.machine s.machine)
    (sourcePath : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root pieces)
    (unitPrefix : ∀ j ≤ source.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape j).G)
    (currentUnit : UnweightedInput s.G) (rootActive : (resumeYield n m 0 T false root s.message).done = false)
    (parkSupported : ∀ i,
      let ch := resumeYield n m 0 T false root s.message
      let z := (onlineStep decomposer n m 0 T φ G false strategy tape)^[i] ch
      z.done = false → z.machine.halted = false → decomposer[z.machine.pc]? = some .yield → z.outputs = ch.outputs →
      RegistersSupported regs (pausedYield decomposer n m 0 T φ G false tape z).machine)
    (rootSpace : 3*s.machine.nm 0 < metadataHead (atContext s.machine 1))
    (rootMetadata : metadataHead (atContext s.machine 1)+9 ≤ s.machine.nr 56)
    (afterMetadata : ∀ j, 17 ≤ j → j ≤ 20 → metadataHead (atContext s.machine 1)+9 ≤ cursor.buffer.nr j)
    (childMetadata : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ cursor.buffer.nr 19 ∧
      metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) k) = 0)
    (confirmDelivery :
      let P := compiledSchedulerChild lead callback decomposer tail
      let step := bernsteinRoutedStep slots P n m T ε G S
      let ticks := 3+((if add then 41 else 24)+(24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))
      let delivered := (step^[ticks] (s,unread)).1
      delivered.machine.pc = resumePre.length → delivered.done = false → delivered.machine.halted = false →
      delivered.machine.nr 1 = 1 → ChildInputArrays delivered.machine n m φ G s.message →
      strategy root.history = s.message) :
    bernsteinNativeRootUpdateSpec (authority := authority) lead tail decomposer callbackPre callbackPost pre post resumePre resumePost
      regs before after callback scan slots n m T ε φ G S strategy ω tape s root unread rootSlot batches ledger
      cursor source park callbackAt publish resume ordered pc live running add id u v message rootGraph
      rootMessage supported safeN safeR fits logBase logStride stream (C := C) (pieces := pieces) matched
      B η strength maxBirth limit archive banks sourcePath unitPrefix currentUnit rootActive parkSupported
      rootSpace rootMetadata afterMetadata childMetadata marks confirmDelivery := by
  unfold bernsteinNativeRootUpdateSpec
  let P := compiledSchedulerChild lead callback decomposer tail
  let ch := resumeYield n m 0 T false root s.message
  let deliveryTicks := 3+((if add then 41 else 24)+(24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,delivery⟩ :=
    schedulerPublish_resumeRoot P pre post resumePre resumePost before after
      (schedulerChildEntry lead.length decomposer root.machine.pc) n m T regs ε φ G S ω s root.machine
      publish resume ordered pc live running add id u v message cursor.parked supported cursor.buffer cursor.input
      cursor.descriptor cursor.nativePC cursor.floor cursor.naturalBank cursor.realBank cursor.arraysNat cursor.arraysReal
      cursor.updateNat cursor.updateReal fits logBase logStride
  obtain ⟨deliveryPC,deliveryRunning,deliveryLive,deliverySlot,noDraw,payload,_,_⟩ := delivery
  have callbackRun := schedulerRouted_of_no_draw slots P n m T ε G S s unread ω deliveryTicks noDraw
  change (bernsteinRoutedStep slots P n m T ε G S)^[deliveryTicks] (s,unread) = _ at callbackRun
  have reply : strategy root.history = s.message := by
    dsimp only at confirmDelivery
    change (let delivered := ((bernsteinRoutedStep slots P n m T ε G S)^[deliveryTicks] (s,unread)).1
      delivered.machine.pc = resumePre.length → delivered.done = false → delivered.machine.halted = false →
      delivered.machine.nr 1 = 1 → ChildInputArrays delivered.machine n m φ G s.message →
      strategy root.history = s.message) at confirmDelivery
    apply confirmDelivery
    · rwa [callbackRun]
    · rwa [callbackRun]
    · rwa [callbackRun]
    · rwa [callbackRun]
    · rwa [callbackRun]
  obtain ⟨nextFrame,later,hasFrame,trail,certified⟩ := sourcePath.next source unitPrefix s.message reply rootActive
    (by rwa [rootGraph])
  let finish := sourcePath.finish
  have nativeEntry : ch = interaction decomposer n m 0 T φ G false strategy tape (source.tick+1) :=
    source.resume s.message reply
  have chMachine : ch.machine = root.machine := (resumeYield_no_charge n m 0 T false root s.message).2.2.2
  have chHistory : ch.history.2.2 = root.history.2.2 := (resumeYield_no_charge n m 0 T false root s.message).2.2.1
  have ⟨more,checks⟩ := bernsteinCertified_update_edits decomposer n m T C φ G strategy tape (source.tick+1) finish
    pieces batches nextFrame later matched trail certified
  rw [← nativeEntry] at more checks
  have decode (i : ℕ) :
      let z := (onlineStep decomposer n m 0 T φ G false strategy tape)^[i] ch
      z.done = false → z.machine.halted = false → decomposer[z.machine.pc]? = some .yield → z.outputs = ch.outputs →
      ∃ edits, decodeEdits (readOutput z.machine).length (readOutput z.machine) = some edits := by
    intro z active alive yield same
    obtain ⟨_,edits,visible,_⟩ := checks i active alive yield same
    exact ⟨edits,visible⟩
  have resume' : P = resumePre++(resumeDispatchCode resumePre.length
      (before++schedulerChildEntry lead.length decomposer ch.machine.pc::after)).map .core++resumePost := by rwa [chMachine]
  have ordered' : ∀ p ∈ before, p < schedulerChildEntry lead.length decomposer ch.machine.pc := by rwa [chMachine]
  obtain ⟨i,ticks,edits,elapsed,outputs,graph,work,reported,parked,vRunning,vLive,vYield,vOutputs,decoded,
    ⟨next,pausedKept,slotsKept⟩,tapes,bases,rootStride,rootLow,untouched,counterRun,
    buffer,nat,real,floor,atPC,controls,arrays,metadata,rootVisit,rootStrength⟩ :=
    schedulerRoot_resume_to_prepass lead tail decomposer callbackPre callbackPost pre post resumePre resumePost regs
      before after callback scan slots n m T ε φ G S strategy ω tape s ch unread batches ledger
      park callbackAt publish resume' ordered' pc live running add id u v message rootMessage rootGraph
      (by rw [chMachine]; exact cursor.parked) supported cursor.buffer cursor.input cursor.descriptor
      (by rw [chMachine]; exact cursor.nativePC)
      cursor.floor cursor.naturalBank cursor.realBank cursor.arraysNat cursor.arraysReal cursor.updateNat cursor.updateReal
      safeN safeR fits rootSlot logBase logStride (by rwa [chHistory]) more decode parkSupported
      rootSpace rootMetadata afterMetadata childMetadata marks
  let v := (onlineStep decomposer n m 0 T φ G false strategy tape)^[i] ch
  let saved := pausedYield decomposer n m 0 T φ G false tape v
  let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
  change v.done = false at vRunning
  change v.machine.halted = false at vLive
  change decomposer[v.machine.pc]? = some .yield at vYield
  change ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).2 = _ at tapes
  have visible : readOutput saved.machine = readOutput v.machine := by
    simp [saved,pausedYield,onlineStep,vRunning,vLive,vYield,deliver_empty_message,readOutput]
  obtain ⟨frameSeen,observed,report,applied,valid,trace,related⟩ := checks i vRunning vLive vYield vOutputs
  have sameEdits : observed = edits := by
    rw [visible] at decoded
    exact Option.some.inj (report.symm.trans decoded)
  subst observed
  have sameGraph : v.G = s.G := (onlineRun_same_outputs_graph ch i vOutputs).trans rootGraph
  rw [sameGraph] at valid
  have archived : BernsteinSamplerArchive strength maxBirth slots B η next.pieces
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).2 authority := by
    intro b member
    exact archive.keep b member (congrFun slotsKept _) (congrFun pausedKept _) (by
      intro fit
      rw [tapes,Function.update_of_ne]
      · exact congrArg unread (Fin.ext (congrFun slotsKept _))
      · intro same
        have equal := congrArg Fin.val same
        have allocated := (ledger.allocated b member).1
        have atSlot := congrFun slotsKept b.start.key
        dsimp at equal
        omega)
  obtain ⟨updatedRoot,updatedTime⟩ := sourceCheckpoint_advance source s.message reply i vRunning vLive vYield
  have memory : BernsteinReplayMemory false limit t.machine t.machine := by
    refine ⟨rfl,rfl,?_,?_,⟨rfl,rfl⟩,?_⟩
    · rw [show t.machine.nr 2 = s.machine.nr 2 from next.cursor.width]
      exact banks.limitFits
    · rw [show t.machine.nr 59 = s.machine.nr 59 from bases 59 (by decide)]
      exact banks.allocation
    · intro ctx room inactive index
      rw [show t.machine.nr 59 = s.machine.nr 59 from bases 59 (by decide)] at inactive
      have fits := banks.limitFits
      have minimum := banks.allocation.1.trans inactive
      have same := untouched ctx (by omega) minimum index
      have prior := banks.fresh ctx room inactive index
      rw [show t.machine.nr 56 = s.machine.nr 56 from next.cursor.offset,
        show t.machine.nr 2 = s.machine.nr 2 from next.cursor.width]
      exact ⟨same.1.trans prior.1,same.2.trans prior.2⟩
  have childTicks := onlineStep_live_work decomposer n m 0 T φ G false strategy tape ch i vRunning vLive
  have resumeWork : ch.work = root.work := by
    simp only [ch,resumeYield]
    split <;> try rfl
    split <;> rfl
  have sourceWork : saved.work = root.work+(i+1) := by
    have pausedWork : saved.work = v.work+1 := by
      simp [saved,pausedYield,onlineStep,vRunning,vLive,vYield,deliver_empty_message]
    rw [pausedWork,childTicks,resumeWork,Nat.add_assoc]
  have newUnit := source.advance_unit unitPrefix s.message reply (by rwa [rootGraph]) i vOutputs
  have resumeOutput : ch.outputs = root.outputs := by
    simp only [ch,resumeYield]
    split <;> try rfl
    split <;> rfl
  have matchFrame : nextFrame = ⟨s.G,readOutput saved.machine,v.work+1⟩ := by
    rw [frameSeen,sameGraph,visible]
  have publishedFrame : saved.outputs = root.outputs++[nextFrame] := by
    rw [matchFrame,← resumeOutput]
    exact reported
  have savedGraph : saved.G = s.G :=
    (pausedYield_visible_frame (n := n) (m := m) (b := 0) (T := T) (ε := φ)
      (G := G) (dec := false) (ω := tape) vRunning vLive vYield).2.1.trans sameGraph
  have throughCursor : ∀ j ≤ updatedRoot.tick, UnweightedInput
      (interaction decomposer n m 0 T φ G false strategy tape j).G := by
    rw [updatedTime]; exact newUnit
  obtain ⟨continuation,_,_⟩ := sourceCheckpoint_checkedAdvance sourcePath updatedRoot throughCursor hasFrame publishedFrame trace
  refine ⟨i,ticks,edits,nextFrame,later,scheduler_root_update_charge add elapsed,outputs,graph,work,publishedFrame,matchFrame,tapes,next,
    ⟨⟨buffer,s.message,?_,arrays,atPC,nat,real,floor,metadata,?_,?_,?_,?_⟩,?_,?_⟩,⟨updatedRoot,updatedTime⟩,archived,memory,bases,rootStride,rootLow,?_,applied,
    valid,trace,related,hasFrame,reply,sourceWork,newUnit,⟨continuation⟩,?_,rootVisit,savedGraph,
    slotsKept,pausedKept,rootStrength⟩
  · change StoredChild regs (atContext t.machine 1) saved.machine
    have rootContext : t.machine.nr 1 = 1 := next.cursor.slot
    have registers : Function.update t.machine.nr 1 1 = t.machine.nr := by
      calc
        _ = Function.update t.machine.nr 1 (t.machine.nr 1) := congrArg _ rootContext.symm
        _ = _ := Function.update_eq_self _ _
    simp only [atContext,registers]
    exact parked
  · rw [controls 17 (by decide) (by decide),controls 21 (by decide) (by decide),controls 19 (by decide) (by decide)]
    exact cursor.arraysNat
  · rw [controls 18 (by decide) (by decide),controls 22 (by decide) (by decide),controls 20 (by decide) (by decide)]
    exact cursor.arraysReal
  · rw [controls 19 (by decide) (by decide),floor,next.cursor.offset,← cursor.floor]
    exact cursor.updateNat
  · rw [controls 20 (by decide) (by decide),floor,next.cursor.offset,← cursor.floor]
    exact cursor.updateReal
  · exact controls
  · change buffer.nr 23 ≤ 4 ∧ buffer.nr 24 ≤ 1
    rw [arrays.updateN.length_eq,arrays.updateR.length_eq,message]
    cases add <;> simp [forwardedMessage]
  · change decodeEdits (readOutput saved.machine).length (readOutput saved.machine) = some edits
    rwa [visible]
  · simpa only [bernsteinRoutedStep,chHistory] using counterRun

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction



theorem solution :
  (∀ (lead tail decomposer callbackPre callbackPost : OnlineProgram)
    (regs : List (Bool × ℕ)) (callback scan slots n m T : ℕ)
    (ε φ : ℝ) (G : Graph) (S rootStrategy : Strategy) (ω rootTape : BucketTape) (s ch : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (batches : List PieceBatch)
    (ledger : SchedulerLiveLedger regs batches s.machine)
    (layout : compiledSchedulerChild lead callback decomposer tail =
      callbackPre ++ schedulerDecompositionCallback callbackPre.length scan regs ++ callbackPost)
    (address : callbackPre.length = callback)
    (pc : s.machine.pc = schedulerChildEntry lead.length decomposer ch.machine.pc)
    (view : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine n m φ G ch.message) (readyLog : ChildLogConfigured s.machine)
    (running : s.done = false) (root : s.machine.nr 1 = 1) (rootFits : 1 < 2^s.machine.nr 2)
    (current : ch.G = s.G)
    (stream : tapes (schedulerActiveSlot slots s) = fun i => rootTape (ch.history.2.2.length+i))
    (more : ∃ i, ch.outputs.length <
      ((onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch).outputs.length)
    (decode : ∀ i, let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch
      v.done = false → v.machine.halted = false → decomposer[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      ∃ edits, decodeEdits (readOutput v.machine).length (readOutput v.machine) = some edits)
    (supported : ∀ i, let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch
      v.done = false → v.machine.halted = false → decomposer[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      RegistersSupported regs (pausedYield decomposer n m 0 T φ G false rootTape v).machine)
    (space : 3*s.machine.nm 0 < metadataHead s.machine) (rootMetadata : metadataHead s.machine+9 ≤ s.machine.nr 56)
    (childMetadata : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56)
    (emptyMarks : ∀ key, s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key) = 0),
    let P := compiledSchedulerChild lead callback decomposer tail
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ k ticks, ∃ edits,
      let before := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[k] ch
      let paused := pausedYield decomposer n m 0 T φ G false rootTape before
      let frame := readOutput paused.machine
      let t := (routed^[ticks] (s,tapes)).1
      ticks ≤ k*(4*s.machine.nr 2+18)+2+(regs.length*(4*s.machine.nr 2+11)+24+(2*(4*s.machine.nr 2+6)+8)+3) ∧
      t.outputs = s.outputs ∧ t.G = s.G ∧ t.work = s.work+ticks ∧
      paused.outputs = ch.outputs ++ [⟨s.G,frame,before.work+1⟩] ∧
      StoredChild regs t.machine paused.machine ∧
      before.done = false ∧ before.machine.halted = false ∧ decomposer[before.machine.pc]? = some .yield ∧
      decodeEdits frame.length frame = some edits ∧
      (∃ ready : SchedulerPassInvariant regs scan paused.machine.pc (s.machine.nr 2) 1 (s.machine.nr 56) frame
        ⟨frameRecordCount edits,(fun _ => 0),batches⟩ edits t,
          ready.pieces.paused = ledger.paused ∧ ready.pieces.slot = ledger.slot) ∧
      (routed^[ticks] (s,tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots s) (fun i => rootTape (before.history.2.2.length+i)) ∧
      (∀ j : Fin 9, t.machine.nm (metadataHead s.machine+j.val) =
        if j.val = 8 then schedulerChildEntry lead.length decomposer (before.machine.pc+1)
        else s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
      (∀ i < s.machine.nr 56, i < metadataHead s.machine ∨ metadataHead s.machine+9 ≤ i →
        t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
      (∀ j, j ∈ ([38,41,57,58,59,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
      t.machine.nr 61 = 2*2^s.machine.nr 2 ∧
      (∀ ctx < 2^s.machine.nr 2, 2 ≤ ctx → ∀ i,
        contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
        contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
      (∀ full seen, unreadActivationTapes full seen = tapes →
        let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
        let slot := schedulerActiveSlot slots s
        counter^[ticks] (s,seen) = (t,Function.update seen slot
          (seen slot+(paused.history.2.2.length-ch.history.2.2.length)))) ∧
      Nonempty (SchedulerRootVisit (fun i => ((routed^[i]) (s,tapes)).1) 0 callback lead.length
        (schedulerChildEntry lead.length decomposer decomposer.length) 1 ticks regs paused.machine.pc) ∧
      t.machine.rr 62 = s.machine.rr 62) ∧
  (∀ (lead tail decomposer callbackPre callbackPost pre post resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (before after : List ℕ) (callback scan slots n m T : ℕ)
    (ε φ : ℝ) (G : Graph) (S rootStrategy : Strategy) (ω rootTape : BucketTape) (s ch : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (batches : List PieceBatch)
    (ledger : SchedulerLiveLedger regs batches s.machine)
    (park : compiledSchedulerChild lead callback decomposer tail =
      callbackPre ++ schedulerDecompositionCallback callbackPre.length scan regs ++ callbackPost)
    (callbackAt : callbackPre.length = callback)
    (publish : compiledSchedulerChild lead callback decomposer tail = pre ++ schedulerPublishCode pre.length resumePre.length regs ++ post)
    (resume : compiledSchedulerChild lead callback decomposer tail = resumePre ++
      (resumeDispatchCode resumePre.length (before++schedulerChildEntry lead.length decomposer ch.machine.pc::after)).map .core ++ resumePost)
    (ordered : ∀ p ∈ before, p < schedulerChildEntry lead.length decomposer ch.machine.pc)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1)
    (childMessage : ch.message = s.message) (childGraph : ch.G = s.G)
    (stored : StoredChild regs (atContext s.machine 1) ch.machine)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (buffers : ArithmeticState)
    {old : EncodedUpdate} (input : ChildInputArrays buffers n m φ G old)
    (savedMetadata : ∀ j : Fin 9, s.machine.nm (metadataHead (atContext s.machine 1)+j.val) =
      buffers.nr (childMetadataRegisters[j.val]'j.isLt))
    (savedPC : buffers.nr 54 = schedulerChildEntry lead.length decomposer ch.machine.pc)
    (bufferFloor : buffers.nr 56 = s.machine.nr 56) (nat : buffers.nm = s.machine.nm) (real : buffers.rm = s.machine.rm)
    (separateN : buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19) (separateR : buffers.nr 18+buffers.nr 22 ≤ buffers.nr 20)
    (roomN : buffers.nr 19+4 ≤ buffers.nr 56) (roomR : buffers.nr 20+1 ≤ buffers.nr 56)
    (safeN : 3*s.machine.nm 0 < buffers.nr 19) (safeR : s.machine.nm 0 < buffers.nr 20)
    (fits : 1 < 2^s.machine.nr 2) (slotsFit : 1 ≤ slots)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (stream : tapes ⟨1,by omega⟩ = fun i => rootTape (ch.history.2.2.length+i))
    (more : ∃ i, ch.outputs.length < ((onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch).outputs.length)
    (decode : ∀ i, let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch
      v.done = false → v.machine.halted = false → decomposer[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      ∃ edits, decodeEdits (readOutput v.machine).length (readOutput v.machine) = some edits)
    (parkSupported : ∀ i, let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch
      v.done = false → v.machine.halted = false → decomposer[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      RegistersSupported regs (pausedYield decomposer n m 0 T φ G false rootTape v).machine)
    (rootSpace : 3*s.machine.nm 0 < metadataHead (atContext s.machine 1))
    (rootMetadata : metadataHead (atContext s.machine 1)+9 ≤ s.machine.nr 56)
    (afterMetadata : ∀ j, 17 ≤ j → j ≤ 20 → metadataHead (atContext s.machine 1)+9 ≤ buffers.nr j)
    (childMetadata : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ buffers.nr 19 ∧
      metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56)
    (marks : ∀ key, s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key) = 0),
    let P := compiledSchedulerChild lead callback decomposer tail
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ (k ticks : ℕ) (edits : List PieceEdit),
      let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[k] ch
      let paused := pausedYield decomposer n m 0 T φ G false rootTape v
      let frame := readOutput paused.machine
      let t := (routed^[ticks] (s,tapes)).1
      ticks ≤ (2*before.length+3)+(3+((if add then 41 else 24)+
        (24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1))))+
        (k*(4*s.machine.nr 2+18)+2+(regs.length*(4*s.machine.nr 2+11)+24+(2*(4*s.machine.nr 2+6)+8)+3)) ∧
      t.outputs = s.outputs ∧ t.G = s.G ∧ t.work = s.work+ticks ∧
      paused.outputs = ch.outputs ++ [⟨s.G,frame,v.work+1⟩] ∧ StoredChild regs t.machine paused.machine ∧
      v.done = false ∧ v.machine.halted = false ∧ decomposer[v.machine.pc]? = some .yield ∧
        v.outputs = ch.outputs ∧ decodeEdits frame.length frame = some edits ∧
      (∃ ready : SchedulerPassInvariant regs scan paused.machine.pc (s.machine.nr 2) 1 (s.machine.nr 56) frame
        ⟨frameRecordCount edits,(fun _ => 0),batches⟩ edits t,
          ready.pieces.paused = ledger.paused ∧ ready.pieces.slot = ledger.slot) ∧
      (routed^[ticks] (s,tapes)).2 = Function.update tapes ⟨1,by omega⟩ (fun i => rootTape (v.history.2.2.length+i)) ∧
      (∀ j, j ∈ ([38,41,57,58,59,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
      t.machine.nr 61 = 2*2^s.machine.nr 2 ∧
      (∀ i < s.machine.nr 56,
        (i < metadataHead (atContext s.machine 1) ∨ metadataHead (atContext s.machine 1)+9 ≤ i) →
        (i < buffers.nr 19 ∨ buffers.nr 19+4 ≤ i) → i ≠ buffers.nr 20 →
        t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
      (∀ ctx < 2^s.machine.nr 2, 2 ≤ ctx → ∀ i,
        contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
        contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
      (∀ full seen, unreadActivationTapes full seen = tapes →
        let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
        let slot : Fin (slots+1) := ⟨1,by omega⟩
        counter^[ticks] (s,seen) = (t,Function.update seen slot
          (seen slot+(paused.history.2.2.length-ch.history.2.2.length)))) ∧
      ∃ nextBuffer : ArithmeticState,
        nextBuffer.nm = t.machine.nm ∧ nextBuffer.rm = t.machine.rm ∧ nextBuffer.nr 56 = t.machine.nr 56 ∧
        nextBuffer.nr 54 = schedulerChildEntry lead.length decomposer paused.machine.pc ∧
        (∀ j, 17 ≤ j → j ≤ 22 → nextBuffer.nr j = buffers.nr j) ∧
        ChildInputArrays nextBuffer n m φ G s.message ∧
        (∀ j : Fin 9, t.machine.nm (metadataHead (atContext t.machine 1)+j.val) =
          nextBuffer.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
        Nonempty (SchedulerRootVisit (fun i => ((routed^[i]) (s,tapes)).1)
          ((2*before.length+3)+(3+((if add then 41 else 24)+(24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))))
          callback lead.length (schedulerChildEntry lead.length decomposer decomposer.length) 1 ticks regs paused.machine.pc) ∧
        t.machine.rr 62 = s.machine.rr 62) ∧
  (∀ {P pre post : OnlineProgram} {regs : List (Bool × ℕ)} {dispatch nativePC slots n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {q : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (ω : BucketTape)
    (layout : P = pre++schedulerDecompositionCallback pre.length dispatch regs++post)
    (pc : q.machine.pc = pre.length) (live : q.machine.halted = false) (running : q.done = false)
    (slotFits : q.machine.nr 1 < 2^q.machine.nr 2)
    (supported : RegistersSupported regs (activeChildState q.machine nativePC))
    (metadataRoom : metadataHead q.machine+9 ≤ q.machine.nr 56)
    (dispatchAfter : pre.length < dispatch),
    let ticks := regs.length*(4*q.machine.nr 2+11)+24+(2*(4*q.machine.nr 2+6)+8)+3
    let raw := onlineStep P n m 0 T ε G false S ω
    let step := bernsteinRoutedStep slots P n m T ε G S
    (raw^[ticks] q).history.2.2 = q.history.2.2 ∧
    (∀ i < ticks,
      let current := (step^[i] (q,unread)).1
      pre.length ≤ current.machine.pc ∧
      current.machine.pc < pre.length+(schedulerDecompositionCallback pre.length dispatch regs).length ∧
      current ∉ schedulerDrawStates P ∧ (0 < i → pre.length < current.machine.pc))) ∧
  (∀ {P : OnlineProgram} {slots rootCallback childCallback resume n m T ticks time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    {root : Fin (slots+1)} {previous next : History}
    (run : BernsteinRootRunTrace P slots rootCallback childCallback resume n m T ticks
      ε G S full s unread root previous next)
    (parked : BernsteinSlotObservation P slots rootCallback childCallback resume n m T ε G S full root previous time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (ordinal : childYieldCount next = childYieldCount previous+1)
    (moreDraws : previous.2.2.length ≤ next.2.2.length)
    (transcript : ∀ i < next.2.2.length, full root i = replayTape next i),
    BernsteinSlotObservation P slots rootCallback childCallback resume n m T ε G S full root next (ticks+time)) ∧
  (∀ {P : OnlineProgram} {slots rootCallback childCallback resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    {root : Fin (slots+1)} {previous next : History}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {prior : SchedulerLiveLedger regs batches s.machine}
    (old : BernsteinPublicObservations P slots rootCallback childCallback resume n m T ε G S full
      s prior unread root previous)
    (run : BernsteinRootRunTrace P slots rootCallback childCallback resume n m T ticks
      ε G S full s unread root previous next)
    (rootSlot : root.val = 1)
    (returned : SchedulerLiveLedger regs batches
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine)
    (matching : ∀ b ∈ batches, returned.slot b.start.key = prior.slot b.start.key ∧
      returned.paused b.start.key = prior.paused b.start.key)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59 =
      s.machine.nr 59)
    (rootAllocated : 1 < s.machine.nr 59)
    (ordinal : childYieldCount next = childYieldCount previous+1)
    (moreDraws : previous.2.2.length ≤ next.2.2.length)
    (transcript : ∀ i < next.2.2.length, full root i = replayTape next i),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinPublicObservations P slots rootCallback childCallback resume n m T ε G S full
      t.1 returned t.2 root next) ∧
  (∀ {P : OnlineProgram} {slots pieceEntry n m T time ticks mount callback lo hi : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots pieceEntry n m T ε G S full time s unread)
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi 1 ticks)
    (rootContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = 1)
    (before : BernsteinQuiet P slots n m T ε G S (s,unread) mount [pieceEntry])
    (after : BernsteinQuiet P slots n m T ε G S
      ((bernsteinRoutedStep slots P n m T ε G S)^[visit.index] (s,unread))
      (ticks-visit.index) [pieceEntry])
    (allocation : s.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59)
    (rootAllocated : 1 < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59),
    let endpoint := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinReplayReach P slots pieceEntry n m T ε G S full (ticks+time) endpoint.1 endpoint.2) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (lead tail decomposer callbackPre callbackPost pre post resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (before after : List ℕ) (callback scan slots n m T : ℕ)
    (ε φ : ℝ) (G : Graph) (S strategy : Strategy) (ω tape : BucketTape)
    (s root : InteractionState) (unread : Fin (slots+1) → BucketTape) (rootSlot : 1 ≤ slots)
    (batches : List PieceBatch) (ledger : SchedulerLiveLedger regs batches s.machine)
    (cursor : BernsteinRootBuffers decomposer lead.length regs n m φ G s.machine root.machine)
    (source : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (park : compiledSchedulerChild lead callback decomposer tail =
      callbackPre++schedulerDecompositionCallback callbackPre.length scan regs++callbackPost)
    (callbackAt : callbackPre.length = callback)
    (publish : compiledSchedulerChild lead callback decomposer tail = pre++schedulerPublishCode pre.length resumePre.length regs++post)
    (resume : compiledSchedulerChild lead callback decomposer tail = resumePre++
      (resumeDispatchCode resumePre.length (before++schedulerChildEntry lead.length decomposer root.machine.pc::after)).map .core++resumePost)
    (ordered : ∀ p ∈ before, p < schedulerChildEntry lead.length decomposer root.machine.pc)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1)
    (rootGraph : (resumeYield n m 0 T false root s.message).G = s.G)
    (rootMessage : (resumeYield n m 0 T false root s.message).message = s.message)
    (supported : RegistersSupported regs (activeChildState s.machine 0))
    (safeN : 3*s.machine.nm 0 < cursor.buffer.nr 19) (safeR : s.machine.nm 0 < cursor.buffer.nr 20)
    (fits : 1 < 2^s.machine.nr 2)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (stream : unread ⟨1,by omega⟩ = fun i => tape (root.history.2.2.length+i))
    {C : ℝ} {pieces : List PieceBatch} (matched : List.Forall₂ SamplerMatchesPiece pieces batches)
    (B : ResourceBounds) (η : ℝ) (strength maxBirth limit : ℕ)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ledger unread authority)
    (banks : BernsteinReplayMemory false limit s.machine s.machine)
    (sourcePath : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root pieces)
    (unitPrefix : ∀ j ≤ source.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape j).G)
    (currentUnit : UnweightedInput s.G) (rootActive : (resumeYield n m 0 T false root s.message).done = false)
    (parkSupported : ∀ i,
      let ch := resumeYield n m 0 T false root s.message
      let z := (onlineStep decomposer n m 0 T φ G false strategy tape)^[i] ch
      z.done = false → z.machine.halted = false → decomposer[z.machine.pc]? = some .yield → z.outputs = ch.outputs →
      RegistersSupported regs (pausedYield decomposer n m 0 T φ G false tape z).machine)
    (rootSpace : 3*s.machine.nm 0 < metadataHead (atContext s.machine 1))
    (rootMetadata : metadataHead (atContext s.machine 1)+9 ≤ s.machine.nr 56)
    (afterMetadata : ∀ j, 17 ≤ j → j ≤ 20 → metadataHead (atContext s.machine 1)+9 ≤ cursor.buffer.nr j)
    (childMetadata : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ cursor.buffer.nr 19 ∧
      metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) k) = 0)
    (confirmDelivery :
      let P := compiledSchedulerChild lead callback decomposer tail
      let step := bernsteinRoutedStep slots P n m T ε G S
      let ticks := 3+((if add then 41 else 24)+(24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))
      let delivered := (step^[ticks] (s,unread)).1
      delivered.machine.pc = resumePre.length → delivered.done = false → delivered.machine.halted = false →
      delivered.machine.nr 1 = 1 → ChildInputArrays delivered.machine n m φ G s.message →
      strategy root.history = s.message),
    bernsteinNativeRootUpdateSpec (authority := authority) lead tail decomposer callbackPre callbackPost pre post resumePre resumePost
      regs before after callback scan slots n m T ε φ G S strategy ω tape s root unread rootSlot batches ledger
      cursor source park callbackAt publish resume ordered pc live running add id u v message rootGraph
      rootMessage supported safeN safeR fits logBase logStride stream (C := C) (pieces := pieces) matched
      B η strength maxBirth limit archive banks sourcePath unitPrefix currentUnit rootActive parkSupported
      rootSpace rootMetadata afterMetadata childMetadata marks confirmDelivery) :=
  ⟨@schedulerRoot_to_prepass,
    @schedulerRoot_resume_to_prepass,
    @bernsteinRootCallback_control,
    @BernsteinSlotObservation.after_root,
    @BernsteinPublicObservations.advance_root,
    @BernsteinReplayReach.advance_root_visit,
    @bernsteinNativeRootUpdate⟩

#print axioms solution
