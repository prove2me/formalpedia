-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_later_frame_specifications
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-17T00:20:42.463536+00:00
-- url     : https://prove2.me/submissions/c1d29fac-e9e5-4e0e-9b92-18d0d5400dcd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_24.hex_69.Def_AdaptiveRefresh_Main_Reduction_SchedulerLaterFrame
import Theorems.hex_30.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_boundaries_specifications
import Theorems.hex_8a.hex_75.Thm_AdaptiveRefresh_Main_Reduction_scheduler_checkpoint_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_f5.hex_59.Thm_AdaptiveRefresh_Main_Reduction_scheduler_replay_frame_batch_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_d4.hex_81.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_restore_specifications
import Theorems.hex_f3.hex_31.Thm_AdaptiveRefresh_Main_Reduction_scheduler_public_update_specifications
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications
import Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open MeasureTheory

namespace AdaptiveRefresh.Main.Reduction

open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

set_option linter.defProp false in
private abbrev scheduler_initial_replay_entry_specifications := @scheduler_dense_boundaries_specifications.1

set_option linter.defProp false in
private abbrev scheduler_published_boundary_specifications := @scheduler_dense_boundaries_specifications.2.2.2

set_option linter.defProp false in
private abbrev bernsteinExecuteFrame_certified := @scheduler_initial_replay_entry_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinReplay_cursor_admin := @scheduler_initial_replay_entry_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayExit.to_publication := @scheduler_published_boundary_specifications.2.1

set_option linter.defProp false in
private abbrev scheduler_replay_invariant_specifications := @scheduler_checkpoint_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_replay_reach_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_sampler_archive_specifications := @scheduler_checkpoint_specifications.2.1

set_option linter.defProp false in
private abbrev scheduler_ledger_observation_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayMemory.administrative := @scheduler_replay_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.advance_routed := @scheduler_replay_reach_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.transport := @scheduler_sampler_archive_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.of_raw := @scheduler_ledger_observation_specifications.1

set_option linter.defProp false in
private abbrev scheduler_quiet_control_specifications := @scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.append := @scheduler_quiet_control_specifications.1

set_option linter.defProp false in
private abbrev BernsteinCheckpointTime.extend := @scheduler_quiet_control_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinRouted_closed_prefix := @scheduler_quiet_control_specifications.2.2.1

set_option linter.defProp false in
private abbrev scheduler_administrative_frame_specifications := @scheduler_replay_frame_batch_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerAdministrativeFrame.of_unchanged := @scheduler_administrative_frame_specifications.1

set_option linter.defProp false in
private abbrev schedulerRouted_of_no_draw := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerInitialGate_online := @scheduler_initial_restore_specifications.2.2

set_option linter.defProp false in
private abbrev schedulerPublishCode_snapshot := @scheduler_public_update_specifications.2.1

set_option linter.defProp false in
private abbrev laterFrame_onlineStep_core_fetch := @child_compiler_specifications.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev SamplerMatchesPiece.advance := @scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SamplerMatchesPiece.fold_advance := @scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev StoredChild.same_banks := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.unchanged := @scheduler_ledger_invariant_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev laterFrame_checkpoints_of_grouped_edits := @piece_batch_specifications.2.2.1

private theorem bernsteinOnlineStep_fetch {P Q : OnlineProgram} {n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : (ℕ → ℝ)} {s : InteractionState}
    (fetch : P[s.machine.pc]? = Q[s.machine.pc]?) :
    onlineStep P n m 0 T ε G false S ω s = onlineStep Q n m 0 T ε G false S ω s := by
  classical
  by_cases stopped : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, stopped]
  cases hQ : Q[s.machine.pc]? with
  | none =>
    have hP : P[s.machine.pc]? = none := fetch.trans hQ
    simp [onlineStep, stopped, hP, hQ]
  | some op =>
    have hP : P[s.machine.pc]? = some op := fetch.trans hQ
    cases op <;> simp [onlineStep, stopped, hP, hQ, arithmeticStep, List.getElem?_map]

private theorem bernsteinStopped_at_later
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : (ℕ → ℝ))
    (s : InteractionState) {i ticks : ℕ} (before : i ≤ ticks)
    (stopped : let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      q.done = true ∨ q.machine.halted = true) :
    (onlineStep P n m 0 T ε G false S ω)^[ticks] s =
      (onlineStep P n m 0 T ε G false S ω)^[i] s := by
  let step := onlineStep P n m 0 T ε G false S ω
  let q := step^[i] s
  have idle : q.done = true ∨ q.machine.halted = true := stopped
  have fixed : step q = q := by simp [step, onlineStep, idle]
  change step^[ticks] s = q
  rw [show ticks = (ticks-i)+i by omega, Function.iterate_add_apply]
  exact Function.iterate_fixed fixed _

theorem onlineStep_output_limits (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (total : s.outputs.length ≤ T+1) (active : s.done = false → s.outputs.length ≤ T) :
    let t := onlineStep P n m b T ε G dec S ω s
    t.outputs.length ≤ T+1 ∧ (t.done = false → t.outputs.length ≤ T) := by
  let step := onlineStep P n m b T ε G dec S ω
  by_cases stopped : s.done = true ∨ s.machine.halted = true
  · simpa [step,onlineStep,stopped] using And.intro total active
  have live : s.done = false := by cases h : s.done <;> simp_all
  have running : s.machine.halted = false := by cases h : s.machine.halted <;> simp_all
  have room := active live
  cases ins : P[s.machine.pc]? with
  | none => simp [step,onlineStep,ins,live,running,total,room]
  | some op =>
    cases op <;> simp [step,onlineStep,ins,live,running,total,room]
    split <;> (try split) <;> simp_all

private theorem popActivationTape_update {k : ℕ} (j : Fin (k+1)) (tapes : Fin (k+1) → BucketTape) :
    popActivationTape j tapes = (tapes j 0,Function.update tapes j (shiftBucketTape (tapes j))) := by
  unfold popActivationTape
  change (tapes j 0,_) = (tapes j 0,_)
  congr 1
  apply (separateActivationTape j).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · change shiftBucketTape (tapes j) = Function.update tapes j (shiftBucketTape (tapes j)) j
    simp
  · funext i
    change tapes (j.succAbove i) = Function.update tapes j (shiftBucketTape (tapes j)) (j.succAbove i)
    rw [Function.update_of_ne (j.succAbove_ne i)]

private theorem checkpoint_fold_key (ids : List ℕ) (p : ExpanderPiece) :
    (ids.foldr (fun id p => eraseFromPiece p id) p).key = p.key := by
  induction ids with
  | nil => rfl
  | cons id ids ih => exact ih

@[simp] private theorem laterCheckpointKey (batch : PieceBatch) :
    batch.checkpoint.key = batch.start.key :=
  checkpoint_fold_key batch.erasedRev batch.start

private theorem checkpoint_advance {batches : List PieceBatch} {edit : PieceEdit} {next : List ExpanderPiece}
    (h : applyPieceEdit (batches.map PieceBatch.checkpoint) edit = some next) :
    (advancePieceBatches batches edit).map PieceBatch.checkpoint = next := by
  have one : applyPieceEdits (batches.map PieceBatch.checkpoint) [edit] = some next := by
    simp [applyPieceEdits, h]
  simpa only [List.foldl_cons, List.foldl_nil] using laterFrame_checkpoints_of_grouped_edits one

private noncomputable def SchedulerLiveLedger.unchanged {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (nat : t.nm = s.nm) (real : t.rm = s.rm)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (metaReg : t.nr 57 = s.nr 57) (next : t.nr 59 = s.nr 59) :
    SchedulerLiveLedger regs batches t where
  slot := live.slot
  paused := live.paused
  buffers := live.buffers
  rows := live.rows
  nodes := live.nodes
  directory := fun key => by simpa [nat,pieceContextAddress,pieceDirectoryAddress,bits,floor] using live.directory key
  keys := live.keys
  slots := live.slots
  absent := live.absent
  allocated := fun b hb => by simpa [next] using live.allocated b hb
  nextFits := by simpa [next,bits] using live.nextFits
  children := fun b hb => (live.children b hb).same_banks rfl bits floor nat real
  metadata := fun b hb j => by simpa [metadataHead,atContext,metaReg,nat] using live.metadata b hb j
  bufferBanks := fun b hb => by simpa [nat,real,floor] using live.bufferBanks b hb
  graph := live.graph
  projected := live.projected
  inactive := live.inactive
  ledger := live.ledger.unchanged nat real bits floor next

private def BernsteinReplayAccount.administrative
    {birthRate eraseRate baseRecords baseWork inputBase records available work : ℕ}
    {s t : ArithmeticState}
    (a : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase records work s)
    (paid : records ≤ available) (frame : SchedulerAdministrativeFrame s t) :
    BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase available work t :=
  ⟨a.charge.skip paid frame.allocation,
    bernsteinReplay_cursor_admin frame a.inputCursor (Nat.add_le_add_left paid _)⟩

private theorem bernsteinGuardAddresses_length (start : ℕ) (addresses : List ℕ) (code : OnlineProgram) :
    (bernsteinGuardAddresses start addresses code).length = code.length := by
  simp [bernsteinGuardAddresses]

private theorem bernsteinGuardAddresses_append (start : ℕ) (addresses : List ℕ) (left right : OnlineProgram) :
    bernsteinGuardAddresses start addresses (left++right) =
      bernsteinGuardAddresses start addresses left ++ bernsteinGuardAddresses (start+left.length) addresses right := by
  have shift (i : ℕ) : start+(i+left.length) = start+left.length+i := by omega
  simp only [bernsteinGuardAddresses,List.mapIdx_append,shift]

private theorem bernsteinGuardAddresses_keep (start : ℕ) (addresses : List ℕ) (code : OnlineProgram)
    (outside : ∀ pc ∈ addresses, pc < start ∨ start+code.length ≤ pc) :
    bernsteinGuardAddresses start addresses code = code := by
  apply List.ext_getElem?
  intro i
  by_cases within : i < code.length
  · have safe : start+i ∉ addresses := by
      intro member
      rcases outside _ member with below | above <;> omega
    simp [bernsteinGuardAddresses,within,safe]
  · rw [List.getElem?_eq_none (by rw [bernsteinGuardAddresses_length]; omega),
      List.getElem?_eq_none (by omega)]

private theorem bernsteinGuardAddresses_fetch
    (P : OnlineProgram) (addresses : List ℕ) (pc : ℕ) :
    (bernsteinGuardAddresses 0 addresses P)[pc]? =
      P[pc]?.map (fun instruction => if pc ∈ addresses then .core .halt else instruction) := by
  simp [bernsteinGuardAddresses]

/-- A live endpoint certifies that none of the protected addresses were
executed. All preceding states agree with the installed program. -/
private theorem bernsteinGuardAddresses_transfer
    (P : OnlineProgram) (addresses : List ℕ) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ) :
    let guarded := onlineStep (bernsteinGuardAddresses 0 addresses P) n m 0 T ε G false S ω
    let installed := onlineStep P n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    endpoint.done = false → endpoint.machine.halted = false →
      (∀ i ≤ ticks, installed^[i] s = guarded^[i] s) ∧
      (∀ i < ticks, (installed^[i] s).machine.pc ∉ addresses) := by
  dsimp only
  let code := bernsteinGuardAddresses 0 addresses P
  let guarded := onlineStep code n m 0 T ε G false S ω
  let installed := onlineStep P n m 0 T ε G false S ω
  intro running live
  have active (i : ℕ) (within : i ≤ ticks) :
      (guarded^[i] s).done = false ∧ (guarded^[i] s).machine.halted = false := by
    by_contra! stopped
    have halted : (guarded^[i] s).done = true ∨ (guarded^[i] s).machine.halted = true := by
      cases hd : (guarded^[i] s).done <;>
        cases hh : (guarded^[i] s).machine.halted <;> simp_all
    have steady := bernsteinStopped_at_later code n m T ε G S ω s within halted
    change guarded^[ticks] s = guarded^[i] s at steady
    rw [steady] at running live
    simp [running,live] at halted
  have safe (i : ℕ) (before : i < ticks) : (guarded^[i] s).machine.pc ∉ addresses := by
    intro blocked
    let q := guarded^[i] s
    have fetched := bernsteinGuardAddresses_fetch P addresses q.machine.pc
    change code[q.machine.pc]? = _ at fetched
    have stop : (guarded q).machine.halted = true := by
      obtain ⟨qRunning,qLive⟩ := active i before.le
      change q.done = false at qRunning
      change q.machine.halted = false at qLive
      change q.machine.pc ∈ addresses at blocked
      cases pc : P[q.machine.pc]? <;>
        simp [guarded,onlineStep,qRunning,qLive,fetched,blocked,pc,arithmeticStep,List.getElem?_map]
    have alive := (active (i+1) (by omega)).2
    rw [Function.iterate_succ_apply'] at alive
    exact Bool.false_ne_true (alive.symm.trans stop)
  have agrees (i : ℕ) (within : i ≤ ticks) : installed^[i] s = guarded^[i] s := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
      apply bernsteinOnlineStep_fetch
      symm
      have outside := safe i (by omega)
      simpa [code,outside] using bernsteinGuardAddresses_fetch P addresses (guarded^[i] s).machine.pc
  exact ⟨agrees,fun i before => by rw [agrees i before.le]; exact safe i before⟩

private theorem bernsteinUpdateReport_enter {P gatePre gatePost : OnlineProgram}
    {normalize prepass childPC bits floor slots n m T : ℕ} {regs : List (Bool × ℕ)}
    {ε : ℝ} {G rows : Graph} {S : Strategy} {ω : BucketTape}
    {scan : FrameScanState} {edits : List PieceEdit} {s : InteractionState}
    {tapes : Fin (slots+1) → BucketTape}
    (layout : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalize prepass)]++gatePost)
    (ready : SchedulerPassInvariant regs gatePre.length childPC bits 1 floor rows scan edits s)
    (tag : s.machine.nr 63 = 2) :
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[2] (s,tapes)
    t.1 = {s with machine := t.1.machine,work := s.work+2} ∧ t.2 = tapes ∧
      ∃ next : SchedulerPassInvariant regs prepass childPC bits 1 floor rows scan edits t.1,
        next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot ∧
        SchedulerAdministrativeFrame s.machine t.1.machine ∧ t.1.machine.nr 63 = 2 := by
  have step := schedulerInitialGate_online P gatePre gatePost 0 normalize prepass n m T ε G S ω s layout
    ready.cursor.pc ready.cursor.live ready.cursor.running
  let q : InteractionState := {s with machine := {s.machine with
    pc := prepass, nr := Function.update s.machine.nr 8 0},work := s.work+2}
  have transitions : (onlineStep P n m 0 T ε G false S ω)^[2] s = q := by
    simpa [q,tag] using step
  have noDraw : ((onlineStep P n m 0 T ε G false S ω)^[2] s).history.2.2 = s.history.2.2 := by
    rw [transitions]
  have routed := schedulerRouted_of_no_draw slots P n m T ε G S s tapes ω 2 noDraw
  change (bernsteinRoutedStep slots P n m T ε G S)^[2] (s,tapes) =
    ((onlineStep P n m 0 T ε G false S ω)^[2] s,tapes) at routed
  dsimp only
  rw [routed,transitions]
  have stay (r : ℕ) (hr : r ≠ 8) : q.machine.nr r = s.machine.nr r := by simp [q,hr]
  let nextLedger : SchedulerLiveLedger regs scan.batches q.machine :=
    ready.pieces.unchanged rfl rfl (stay 2 (by decide)) (stay 56 (by decide))
    (stay 57 (by decide)) (stay 59 (by decide))
  refine ⟨rfl,rfl,⟨⟨⟨rfl,ready.cursor.live,ready.cursor.running,?_,
    (stay 1 (by decide)).trans ready.cursor.slot,(stay 2 (by decide)).trans ready.cursor.width,
    (stay 56 (by decide)).trans ready.cursor.offset,(stay 12 (by decide)).trans ready.cursor.stride,
    (stay 60 (by decide)).trans ready.cursor.count,?_,ready.cursor.decodes⟩,
    ready.remaining,ready.table,nextLedger⟩,rfl,rfl,
    SchedulerAdministrativeFrame.of_unchanged (stay 2 (by decide)) (stay 56 (by decide))
      (stay 59 (by decide)) (stay 57 (by decide)) (stay 41 (by decide)) (stay 63 (by decide)) (stay 58 (by decide)) rfl rfl
      ⟨stay 38 (by decide),stay 61 (by decide),rfl⟩,
      (stay 63 (by decide)).trans tag⟩⟩
  · simpa [readOutput,activeChildState,contextBankView,q] using ready.cursor.buffer
  · simpa [physicalChildCell,q] using ready.cursor.cursor

private theorem SamplerMatchesPiece.edit_view {pieces samplers : List PieceBatch}
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers) :
    (pieces.map PieceBatch.checkpoint).map (fun p => (p.key,p.live)) =
      (samplers.map PieceBatch.checkpoint).map (fun p => (p.key,p.live)) := by
  induction matched with
  | nil => rfl
  | @cons p q ps qs h _ ih =>
    simp only [List.map_cons,laterCheckpointKey,h.key,h.live,ih]

private theorem SamplerMatchesPiece.valid_edit {pieces samplers : List PieceBatch}
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers) (edit : PieceEdit)
    {next : List ExpanderPiece}
    (valid : applyPieceEdit (pieces.map PieceBatch.checkpoint) edit = some next) :
    ∃ after, applyPieceEdit (samplers.map PieceBatch.checkpoint) edit = some after := by
  let p := pieces.map PieceBatch.checkpoint
  let q := samplers.map PieceBatch.checkpoint
  let view : ExpanderPiece → ℕ × Graph := fun b => (b.key,b.live)
  have same : p.map view = q.map view := SamplerMatchesPiece.edit_view matched
  have presence (key : ℕ) : p.any (fun a => a.key == key) = q.any (fun a => a.key == key) := by
    have obs := congrArg (fun records : List (ℕ × Graph) => records.any (fun a => a.1 == key)) same
    simpa only [List.any_map,Function.comp_def,view] using obs
  have selection (key : ℕ) :
      (p.find? (fun a => a.key == key)).map view = (q.find? (fun a => a.key == key)).map view := by
    have obs := congrArg (fun records : List (ℕ × Graph) => records.find? (fun a => a.1 == key)) same
    simpa only [List.find?_map,Function.comp_def,view] using obs
  change applyPieceEdit p edit = some next at valid
  change ∃ after, applyPieceEdit q edit = some after
  cases edit with
  | create key parents edges =>
    cases hp : p.any (fun a => a.key == key)
    · have hq := (presence key).symm.trans hp
      simp [applyPieceEdit,hq]
    · simp [applyPieceEdit,hp] at valid
  | remove key =>
    cases hp : p.any (fun a => a.key == key)
    · simp [applyPieceEdit,hp] at valid
    · have hq := (presence key).symm.trans hp
      simp [applyPieceEdit,hq]
  | eraseEdge key id =>
    cases hp : p.find? (fun a => a.key == key) with
    | none => simp [applyPieceEdit,hp] at valid
    | some a =>
      cases hq : q.find? (fun a => a.key == key) with
      | none =>
        have selected := selection key
        simp [hp,hq] at selected
      | some b =>
        have equal : a.live = b.live := by
          have selected := selection key
          rw [hp,hq] at selected
          exact (congrArg Prod.snd (Option.some.inj selected))
        have present : ∃ e ∈ a.live, e.id = id := by
          simp [applyPieceEdit,hp] at valid
          exact valid.1
        rw [equal] at present
        simp [applyPieceEdit,hq,present]

private theorem SamplerMatchesPiece.valid_edits {pieces samplers : List PieceBatch}
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers) (edits : List PieceEdit)
    {next : List ExpanderPiece} (valid : applyPieceEdits (pieces.map PieceBatch.checkpoint) edits = some next) :
    applyPieceEdits (samplers.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches samplers).map PieceBatch.checkpoint) := by
  induction edits generalizing pieces samplers with
  | nil => rfl
  | cons edit rest ih =>
    simp only [applyPieceEdits] at valid
    cases original : applyPieceEdit (pieces.map PieceBatch.checkpoint) edit with
    | none => simp [original] at valid
    | some p =>
      have validRest : applyPieceEdits p rest = some next := by simpa [original] using valid
      obtain ⟨q,rebased⟩ := SamplerMatchesPiece.valid_edit matched edit original
      have continuable := ih (SamplerMatchesPiece.advance matched edit) ((checkpoint_advance original).symm ▸ validRest)
      simp only [applyPieceEdits,rebased,List.foldl_cons]
      change applyPieceEdits q rest = _
      rw [← checkpoint_advance rebased]
      exact continuable

private theorem bernsteinUpdateFrame_prepare {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P gatePre gatePost : OnlineProgram) (regs : List (Bool × ℕ))
    (normalize prepass childPC bits floor slots limit n m T strength maxBirth : ℕ)
    (ε C φ η : ℝ) (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (frame : Snapshot) (later : List Snapshot)
    (pieces samplers : List PieceBatch) (edits : List PieceEdit)
    (layout : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalize prepass)]++gatePost)
    (ready : SchedulerPassInvariant regs gatePre.length childPC bits 1 floor frame.H
      ⟨frameRecordCount edits,fun _ => 0,samplers⟩ edits s)
    (decoded : decodeEdits frame.H.length frame.H = some edits) (tag : s.machine.nr 63 = 2)
    (certified : ValidDecompositionTrace C φ n m (pieces.map PieceBatch.checkpoint) (frame::later))
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (banks : BernsteinReplayMemory false limit s.machine s.machine) :
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[2] (s,tapes)
    ∃ next : SchedulerPassInvariant regs prepass childPC bits 1 floor frame.H
        ⟨frameRecordCount edits,fun _ => 0,samplers⟩ edits t.1,
      t.1 = {s with machine := t.1.machine,work := s.work+2} ∧ t.2 = tapes ∧
      BernsteinSamplerArchive strength maxBirth slots B η next.pieces t.2 authority ∧
      BernsteinReplayMemory false limit s.machine t.1.machine ∧
      applyPieceEdits (samplers.map PieceBatch.checkpoint) edits =
        some ((edits.foldl advancePieceBatches samplers).map PieceBatch.checkpoint) ∧
      ValidDecomposition C φ n m frame.G ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) ∧
      ValidDecompositionTrace C φ n m ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) later ∧
      List.Forall₂ SamplerMatchesPiece (edits.foldl advancePieceBatches pieces) (edits.foldl advancePieceBatches samplers) ∧
      SchedulerAdministrativeFrame s.machine t.1.machine ∧ t.1.machine.nr 63 = 2 ∧
      next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot := by
  obtain ⟨original,_,decodedSource,applied,valid,tail⟩ := certified
  have equal : original = edits := Option.some.inj (decodedSource.symm.trans decoded)
  subst original
  have checkpoints := laterFrame_checkpoints_of_grouped_edits applied
  rw [← checkpoints] at valid tail
  obtain ⟨status,streams,next,paused,kept,administrative,tagKept⟩ :=
    bernsteinUpdateReport_enter (slots := slots) (n := n) (m := m) (T := T) (ε := ε)
      (G := G) (S := S) (ω := ω) (tapes := tapes) layout ready tag
  refine ⟨next,status,streams,?_,banks.administrative administrative,
    SamplerMatchesPiece.valid_edits matched edits applied,valid,tail,
    SamplerMatchesPiece.fold_advance matched edits,administrative,tagKept,paused,kept⟩
  exact archive.transport (fun _ hb => hb) (fun b _ => congrFun kept b.start.key)
    (fun b _ => congrFun paused b.start.key) streams

/-- The native root has produced a certified source report. Move the actual
routed state through the update gate and initialize the next replay cursor.
The tape view and original absolute execution remain fixed through the gate. -/
private theorem bernstein59_enter_update_pass
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P gatePre gatePost : OnlineProgram) (regs : List (Bool × ℕ))
    (normalize prepass childPC bits floor slots limit n m T strength maxBirth absolute : ℕ)
    (ε C φ η : ℝ) (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes full : Fin (slots+1) → BucketTape)
    (frame : Snapshot) (later : List Snapshot) (pieces samplers : List PieceBatch) (edits : List PieceEdit)
    (layout : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalize prepass)]++gatePost)
    (ready : SchedulerPassInvariant regs gatePre.length childPC bits 1 floor frame.H
      ⟨frameRecordCount edits,fun _ => 0,samplers⟩ edits s)
    (decoded : decodeEdits frame.H.length frame.H = some edits) (tag : s.machine.nr 63 = 2)
    (certified : ValidDecompositionTrace C φ n m (pieces.map PieceBatch.checkpoint) (frame::later))
    (matching : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (banks : BernsteinReplayMemory false limit s.machine s.machine)
    (position : BernsteinCheckpointTime P slots n m T ε G S full absolute (s,tapes)) :
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[2] (s,tapes)
    ∃ next : SchedulerPassInvariant regs prepass childPC bits 1 floor frame.H
        ⟨frameRecordCount edits,fun _ => 0,samplers⟩ edits t.1,
      BernsteinCheckpointTime P slots n m T ε G S full (2+absolute) t ∧
      t.1.outputs = s.outputs ∧ t.1.G = s.G ∧ t.1.work = s.work+2 ∧ t.2 = tapes ∧
      BernsteinSamplerArchive strength maxBirth slots B η next.pieces t.2 authority ∧
      BernsteinReplayMemory false limit s.machine t.1.machine ∧
      applyPieceEdits (samplers.map PieceBatch.checkpoint) edits =
        some ((edits.foldl advancePieceBatches samplers).map PieceBatch.checkpoint) ∧
      ValidDecomposition C φ n m frame.G ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) ∧
      ValidDecompositionTrace C φ n m ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) later ∧
      List.Forall₂ SamplerMatchesPiece (edits.foldl advancePieceBatches pieces) (edits.foldl advancePieceBatches samplers) ∧
      SchedulerAdministrativeFrame s.machine t.1.machine ∧ t.1.machine.nr 63 = 2 ∧
      next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot := by
  obtain ⟨next,shape,tape,stored,mem,legal,decomposition,trace,related,admin,tag',paused,kept⟩ :=
    bernsteinUpdateFrame_prepare P gatePre gatePost regs normalize prepass childPC bits floor slots limit
      n m T strength maxBirth ε C φ η B G S ω s tapes frame later pieces samplers edits layout ready
      decoded tag certified matching archive banks
  have outputs := congrArg InteractionState.outputs shape
  have graph := congrArg InteractionState.G shape
  have work := congrArg InteractionState.work shape
  exact ⟨next,position.extend rfl,outputs,graph,work,tape,stored,mem,legal,decomposition,trace,related,admin,tag',paused,kept⟩

private theorem bernstein59_update_gate_quiet
    {P pre post : OnlineProgram} {normalize prepass slots n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape} {«protected» : List ℕ}
    (ω : BucketTape)
    (layout : P = pre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalize prepass)]++post)
    (atGate : s.machine.pc = pre.length) (running : s.done = false) (live : s.machine.halted = false)
    (first : pre.length ∉ «protected») (second : pre.length+1 ∉ «protected») :
    BernsteinQuiet P slots n m T ε G S (s,unread) 2 «protected» := by
  let step := onlineStep P n m 0 T ε G false S ω
  have effect := schedulerInitialGate_online P pre post 0 normalize prepass n m T ε G S ω s
    layout atGate live running
  have history : ((step^[2]) s).history.2.2 = s.history.2.2 := by
    change ((onlineStep P n m 0 T ε G false S ω)^[2] s).history.2.2 = _
    rw [effect]
  refine BernsteinQuiet.of_raw ω history ?_
  intro i before
  interval_cases i
  · simpa only [step,Function.iterate_zero_apply,atGate] using first
  · have fetch : P[s.machine.pc]? = some (.core (.natConst 8 0)) := by
      rw [atGate,layout,List.append_assoc,List.getElem?_append_right (Nat.le_refl _)]
      simp
    have core : (onlineCoreCode P)[s.machine.pc]? = some (.natConst 8 0) := by
      simp [onlineCoreCode,List.getElem?_map,fetch]
    have next : (step s).machine.pc = pre.length+1 := by
      change (onlineStep P n m 0 T ε G false S ω s).machine.pc = _
      rw [laterFrame_onlineStep_core_fetch P n m 0 T ε G false S ω s _ running live fetch]
      simp [arithmeticStep,live,core] <;> rw [atGate]
    change (step^[1] s).machine.pc ∉ «protected»
    rw [Function.iterate_one,next]
    exact second

private theorem bernstein59_execute_later_frame
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (gate erase birth childPC bits floor slots limit n m T strength maxBirth birthRate eraseRate : ℕ)
    (ε η : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (edits : List PieceEdit) (batches : List PieceBatch)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (origin : ArithmeticState)
    (baseRecords baseWork inputBase : ℕ)
    (scanBlock : P = scanPre++(schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core++scanPost)
    (retireBlock : P = retirePre++schedulerRetireCode retirePre.length scanPre.length++retirePost)
    (replayBlock : P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birth).map .core++replayPost)
    (coordinator : ℕ) (scanAbove : coordinator ≤ scanPre.length)
    (retireAbove : coordinator ≤ retirePre.length) (replayAbove : coordinator ≤ replayPre.length)
    («protected» : List ℕ)
    (protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length gate erase birth).length)
    (fits : 1 < 2^bits) (decoded : decodeEdits rows.length rows = some edits)
    (valid : applyPieceEdits (batches.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (memory : BernsteinReplayMemory false limit origin s.machine)
    (allocation : s.machine.nr 59+edits.countP PieceEdit.creates ≤ limit)
    (Keep : InteractionState → (Fin (slots+1) → BucketTape) → Prop)
    (keepInitially : Keep s tapes)
    (keepAdmin : ∀ q unread ticks, Keep q unread → 3*q.machine.nm 0 < 8*2^bits →
      let r := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      r.history.2.2 = q.history.2.2 → SchedulerAdministrativeFrame q.machine r.machine →
      (∀ i < ticks, coordinator ≤ ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc) → Keep r unread)
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (observeInitially : Observe s ready.pieces tapes)
    (observeAdmin : ∀ q unread ticks {before after : List PieceBatch}
      (old : SchedulerLiveLedger regs before q.machine),
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerLiveLedger regs after t.machine,
      Observe q old unread → 3*q.machine.nm 0 < 8*2^bits →
      q.machine.nr 2 = bits → q.machine.nr 56 = floor → q.machine.nr 57 = 8*2^bits →
      t.history.2.2 = q.history.2.2 → SchedulerAdministrativeFrame q.machine t.machine →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      Observe t next unread)
    (Lifetime : ∀ {pieces : List PieceBatch} {q : ArithmeticState},
      SchedulerLiveLedger regs pieces q → List ChildWorkAccount → Prop)
    (lifetimeAdmin : ∀ {before after : List PieceBatch} {q r : ArithmeticState}
      (old : SchedulerLiveLedger regs before q) (next : SchedulerLiveLedger regs after r) entries,
      r.nr 59 = q.nr 59 →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      Lifetime old entries → Lifetime next entries)
    (initialAccount : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase 0 0 s.machine)
    (initialLifetime : Lifetime ready.pieces initialAccount.charge.charge.accounts)
    (arenaFloor : floor = 32*2^bits) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (arenaRegisters : ∀ q unread, Keep q unread → q.machine.nr 57 = 8*2^bits ∧ q.machine.nr 41 = 8*2^bits)
    (create : ∀ scan key parents edges rest q unread records spent
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) q),
      .create key parents edges ∈ edits →
      BernsteinReplayEdits scan (.create key parents edges::rest) (edits.foldl advancePieceBatches batches) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory false limit origin q.machine → Keep q unread → Observe q state.pieces unread →
      q.machine.nr 59+(.create key parents edges::rest).countP PieceEdit.creates ≤ limit →
      .remove key ∉ rest →
      records+pieceEditRecords (.create key parents edges) ≤ frameRecordCount edits →
      ∀ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase records spent q.machine,
      Lifetime state.pieces account.charge.charge.accounts →
      Nonempty (Bernstein59EditReceipt (authority := authority) P regs replayPre.length childPC
        bits floor slots limit n m T strength maxBirth birthRate eraseRate ε η B G rows S origin Keep Observe Lifetime
        baseRecords baseWork inputBase records spent scan (.create key parents edges) rest q unread))
    (delete : ∀ scan key id rest q unread records spent
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge key id::rest) q),
      .eraseEdge key id ∈ edits →
      BernsteinReplayEdits scan (.eraseEdge key id::rest) (edits.foldl advancePieceBatches batches) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory false limit origin q.machine → Keep q unread → Observe q state.pieces unread →
      q.machine.nr 59+(.eraseEdge key id::rest).countP PieceEdit.creates ≤ limit →
      .remove key ∉ rest →
      ∀ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase records spent q.machine,
      Lifetime state.pieces account.charge.charge.accounts →
      Nonempty (Bernstein59EditReceipt (authority := authority) P regs replayPre.length childPC
        bits floor slots limit n m T strength maxBirth birthRate eraseRate ε η B G rows S origin Keep Observe Lifetime
        baseRecords baseWork inputBase records spent scan (.eraseEdge key id) rest q unread)) :
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ finished : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          ⟨0,fun _ => 0,edits.foldl advancePieceBatches batches⟩ [] t.1,
        BernsteinSamplerArchive strength maxBirth slots B η finished.pieces t.2 authority ∧
        BernsteinReplayMemory false limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧ ∃ administrative active,
          t.1.work = s.work+administrative+active ∧
          administrative ≤ (28*bits+158)*edits.length+(8*bits+75)*ready.pieces.retirementRows edits+(8*bits+25) ∧
          (∃ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
            (frameRecordCount edits) active t.1.machine, Lifetime finished.pieces account.charge.charge.accounts) ∧
          Observe t.1 finished.pieces t.2 := by
  let Account records work {pieces : List PieceBatch} {q : ArithmeticState}
      (ledger : SchedulerLiveLedger regs pieces q) :=
    ∃ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase records work q,
      Lifetime ledger account.charge.charge.accounts
  have whole := bernsteinExecuteFrame_certified P scanPre scanPost replayPre replayPost retirePre retirePost
    gate erase birth childPC bits floor slots limit n m T strength maxBirth 0 regs ε η B G rows
    S ω edits batches s tapes false origin scanBlock retireBlock replayBlock coordinator scanAbove retireAbove replayAbove «protected» protection
    fits decoded valid ready archive memory
    allocation Keep keepInitially keepAdmin Observe observeInitially observeAdmin
    Account ⟨initialAccount,initialLifetime⟩
    (by
      rintro records spent available before after q r old next paid frame retained ⟨cert,linked⟩
      exact ⟨cert.administrative paid frame,lifetimeAdmin old next _ frame.allocation retained linked⟩) arenaFloor packed arenaRegisters
    (by
      intro scan edit rest q unread state member logical stored mem kept observed budget living records spent fits charged
      obtain ⟨charged,linked⟩ := charged
      have checked : Nonempty (Bernstein59EditReceipt (authority := authority) P regs replayPre.length childPC
          bits floor slots limit n m T strength maxBirth birthRate eraseRate ε η B G rows S origin Keep Observe Lifetime
          baseRecords baseWork inputBase records spent scan edit rest q unread) := by
        cases edit with
        | create key parents edges =>
          exact create scan key parents edges rest q unread records spent state member logical stored mem kept observed budget living fits charged linked
        | eraseEdge key id =>
          exact delete scan key id rest q unread records spent state member logical stored mem kept observed budget living charged linked
        | remove key => exact False.elim living
      obtain ⟨receipt⟩ := checked
      exact ⟨receipt.ticks,receipt.next,receipt.archive,receipt.memory,receipt.outputs,
        receipt.graph,receipt.work,receipt.allocation,by simp,receipt.kept,⟨receipt.account,receipt.lifetime⟩,receipt.observed⟩)
  obtain ⟨ticks,finished,archive',mem',outputs,graph,issued,kept,administrative,active,work,scan,_,account,observed⟩ := whole
  exact ⟨ticks,finished,archive',mem',outputs,graph,issued,kept,administrative,active,work,scan,account,observed⟩

private theorem BernsteinReplayReach.output_horizon
    {P : OnlineProgram} {slots entry n m T time : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (reach : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (running : s.done = false) : s.outputs.length < T+1 := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  let start := (({G := G} : InteractionState),full)
  have bound (i : ℕ) : let q := (step^[i] start).1
      q.outputs.length ≤ T+1 ∧ (q.done = false → q.outputs.length ≤ T) := by
    induction i with
    | zero => exact ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      let q := step^[i] start
      change (step q).1.outputs.length ≤ T+1 ∧
        ((step q).1.done = false → (step q).1.outputs.length ≤ T)
      by_cases draw : q.1 ∈ schedulerDrawStates P
      · have ordinary := onlineStep_output_limits P n m 0 T ε G false S
          (fun _ => q.2 (schedulerActiveSlot slots q.1) 0) q.1 ih.1 ih.2
        simpa only [step,bernsteinRoutedStep,optionalSchedulerDraw,if_pos draw,popActivationTape_update] using ordinary
      · have ordinary := onlineStep_output_limits P n m 0 T ε G false S (fun _ => 0) q.1 ih.1 ih.2
        simpa only [step,bernsteinRoutedStep,optionalSchedulerDraw,if_neg draw] using ordinary
  have reached := bound time
  rw [reach.position] at reached
  exact Nat.lt_succ_of_le (reached.2 running)

/-- The gate, restoration, and public yield leave each future sampler slot
unused. The proof reuses the same exit run with the native blocks guarded. -/
private theorem BernsteinReplayExit.publication_quiet_at
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth resume bits floor slots n m T maxBirth strength childPC : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (ω : BucketTape)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s unread authority)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    («protected» : List ℕ)
    (replayOutside : ∀ pc ∈ «protected», pc < replayPre.length ∨
      replayPre.length+(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).length ≤ pc)
    (gateOutside : ∀ pc ∈ «protected», pc < gatePre.length ∨ gatePre.length+2 ≤ pc)
    (restoreOutside : ∀ pc ∈ «protected», pc < restorePre.length ∨
      restorePre.length+(schedulerInitialRestoreCode restorePre.length publishPre.length).length ≤ pc)
    (publishOutside : publishPre.length ∉ «protected») :
    BernsteinQuiet P slots n m T ε G S (s,unread) (bernsteinReplayExitTicks s.machine+1) «protected» := by
  let guarded := bernsteinGuardAddresses 0 «protected» P
  let pres := bernsteinGuardAddresses 0 «protected»
  have len (pre : OnlineProgram) : (pres pre).length = pre.length :=
    bernsteinGuardAddresses_length 0 «protected» pre
  have place (pre code post : OnlineProgram) (layout : P = pre++code++post)
      (outside : ∀ pc ∈ «protected», pc < pre.length ∨ pre.length+code.length ≤ pc) :
      guarded = pres pre++code++bernsteinGuardAddresses (pre.length+code.length) «protected» post := by
    change bernsteinGuardAddresses 0 «protected» P = _
    rw [layout,List.append_assoc,bernsteinGuardAddresses_append,Nat.zero_add,
      bernsteinGuardAddresses_append,bernsteinGuardAddresses_keep _ _ _ outside]
    simp only [List.append_assoc,pres]
  let replayCode := (schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map OnlineInstruction.core
  let gateCode : OnlineProgram := [.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]
  let restoreCode := (schedulerInitialRestoreCode restorePre.length publishPre.length).map OnlineInstruction.core
  have replayGuard : guarded = pres replayPre++
      (schedulerFrameReplayCode (pres replayPre).length (pres gatePre).length erase birth).map .core++
      bernsteinGuardAddresses (replayPre.length+replayCode.length) «protected» replayPost := by
    rw [len,len]
    exact place replayPre replayCode replayPost replay (by simpa [replayCode] using replayOutside)
  have gateGuard : guarded = pres gatePre++
      [.core (.natConst 8 1),.core (.natBranch 63 8 (pres restorePre).length (pres publishPre).length)]++
      bernsteinGuardAddresses (gatePre.length+gateCode.length) «protected» gatePost := by
    rw [len,len]
    exact place gatePre gateCode gatePost gate (by simpa [gateCode] using gateOutside)
  have restoreGuard : guarded = pres restorePre++
      (schedulerInitialRestoreCode (pres restorePre).length (pres publishPre).length).map .core++
      bernsteinGuardAddresses (restorePre.length+restoreCode.length) «protected» restorePost := by
    rw [len,len]
    exact place restorePre restoreCode restorePost restore (by simpa [restoreCode] using restoreOutside)
  have cursor : BernsteinReplayExit (pres replayPre).length regs C φ ε A B bits floor slots
      n m maxBirth strength childPC s unread authority := by simpa only [len] using ready
  obtain ⟨extra,status,_,_,_,duration,_,next,_,_,_⟩ :=
    cursor.to_publication (T := T) (G := G) (S := S) ω replayGuard gateGuard restoreGuard
  subst extra
  let ticks := bernsteinReplayExitTicks s.machine
  let gstep := bernsteinRoutedStep slots guarded n m T ε G S
  let raw := onlineStep P n m 0 T ε G false S ω
  let step := bernsteinRoutedStep slots P n m T ε G S
  let finish := (gstep^[ticks] (s,unread)).1
  have projected := congrArg (fun q : InteractionState => q.history.2.2) status
  have history : finish.history.2.2 = s.history.2.2 := projected
  have guardedEnd := bernsteinRouted_closed_prefix guarded slots n m T ε G S ω s unread ticks history ticks le_rfl
  have physical : finish = (onlineStep guarded n m 0 T ε G false S ω)^[ticks] s := congrArg Prod.fst guardedEnd
  have active : ((onlineStep guarded n m 0 T ε G false S ω)^[ticks] s).done = false :=
    (congrArg InteractionState.done physical).symm.trans next.running
  have live : ((onlineStep guarded n m 0 T ε G false S ω)^[ticks] s).machine.halted = false :=
    (congrArg (fun q : InteractionState => q.machine.halted) physical).symm.trans next.live
  obtain ⟨same,window⟩ := bernsteinGuardAddresses_transfer P «protected» n m T ε G S ω s ticks active live
  have endpoint : raw^[ticks] s = finish := (same ticks le_rfl).trans physical.symm
  have consumed : (raw^[ticks] s).history.2.2 = s.history.2.2 := by rwa [endpoint]
  have «prefix» : BernsteinQuiet P slots n m T ε G S (s,unread) ticks «protected» :=
    BernsteinQuiet.of_raw ω consumed window
  have atPublish : finish.machine.pc = publishPre.length := next.pc.trans (len publishPre)
  have yieldRaw := schedulerPublishCode_snapshot publishPre publishPost regs resume n m T ε G S ω finish
    atPublish next.running next.live
  rw [← publish] at yieldRaw
  have yieldQuiet : BernsteinQuiet P slots n m T ε G S (finish,unread) 1 «protected» := by
    apply BernsteinQuiet.of_raw ω
    · simpa only [Function.iterate_one] using yieldRaw.2.2
    · intro i hi
      have zero : i = 0 := by omega
      simpa [zero,atPublish] using publishOutside
  have route := schedulerRouted_of_no_draw slots P n m T ε G S s unread ω ticks consumed
  apply «prefix».append
  rw [show step^[ticks] (s,unread) = (raw^[ticks] s,unread) from route,endpoint]
  exact yieldQuiet

private theorem BernsteinReplayExit.publication_quiet
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth resume bits floor slots n m T maxBirth strength childPC pieceEntry : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (ω : BucketTape)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s unread authority)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (replayAbove : pieceEntry+1 ≤ replayPre.length) (gateAbove : pieceEntry+1 ≤ gatePre.length)
    (restoreAbove : pieceEntry+1 ≤ restorePre.length) (publishAbove : pieceEntry+1 ≤ publishPre.length) :
    BernsteinQuiet P slots n m T ε G S (s,unread) (bernsteinReplayExitTicks s.machine+1) [pieceEntry] := by
  apply ready.publication_quiet_at ω replay gate restore publish [pieceEntry]
  · intro pc member
    have same := List.mem_singleton.mp member
    left
    omega
  · intro pc member
    have same := List.mem_singleton.mp member
    left
    omega
  · intro pc member
    have same := List.mem_singleton.mp member
    left
    omega
  · simpa only [List.mem_singleton] using (show publishPre.length ≠ pieceEntry by omega)

private theorem bernstein59_after_publication_carry
    {P decomposer : OnlineProgram} {entry pieceEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate time ticks : ℕ}
    {C φ ε : ℝ} {samplerBounds : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {forbidden : List ℕ}
    {first frame : Snapshot} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (prior : BernsteinReplayReach P slots pieceEntry n m T ε G S full time s unread)
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden)
    («protected» : pieceEntry ∈ forbidden) :
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    s.machine.nr 59 ≤ t.1.machine.nr 59 →
    Nonempty (BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth
      strength limit rootRate adminRate birthRate eraseRate G S strategy tape full first frame t.1 t.2 authority) →
    Nonempty (BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth
      strength limit rootRate adminRate birthRate eraseRate G S strategy tape full first frame t.1 t.2 authority) ∧
      ∃ finalTime, BernsteinReplayReach P slots pieceEntry n m T ε G S full finalTime t.1 t.2 := by
  dsimp only
  intro allocation published
  exact ⟨published,ticks+time,quiet.advance_routed prior «protected» allocation⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

theorem solution :
  (∀ (start : ℕ) (addresses : List ℕ) (code : OnlineProgram),
    (bernsteinGuardAddresses start addresses code).length = code.length) ∧
  (∀ (start : ℕ) (addresses : List ℕ) (left right : OnlineProgram),
    bernsteinGuardAddresses start addresses (left++right) =
      bernsteinGuardAddresses start addresses left ++ bernsteinGuardAddresses (start+left.length) addresses right) ∧
  (∀ (start : ℕ) (addresses : List ℕ) (code : OnlineProgram)
    (outside : ∀ pc ∈ addresses, pc < start ∨ start+code.length ≤ pc),
    bernsteinGuardAddresses start addresses code = code) ∧
  (∀ (P : OnlineProgram) (addresses : List ℕ) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ),
    let guarded := onlineStep (bernsteinGuardAddresses 0 addresses P) n m 0 T ε G false S ω
    let installed := onlineStep P n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    endpoint.done = false → endpoint.machine.halted = false →
      (∀ i ≤ ticks, installed^[i] s = guarded^[i] s) ∧
      (∀ i < ticks, (installed^[i] s).machine.pc ∉ addresses)) ∧
  (∀ {P gatePre gatePost : OnlineProgram}
    {normalize prepass childPC bits floor slots n m T : ℕ} {regs : List (Bool × ℕ)}
    {ε : ℝ} {G rows : Graph} {S : Strategy} {ω : BucketTape}
    {scan : FrameScanState} {edits : List PieceEdit} {s : InteractionState}
    {tapes : Fin (slots+1) → BucketTape}
    (layout : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalize prepass)]++gatePost)
    (ready : SchedulerPassInvariant regs gatePre.length childPC bits 1 floor rows scan edits s)
    (tag : s.machine.nr 63 = 2),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[2] (s,tapes)
    t.1 = {s with machine := t.1.machine,work := s.work+2} ∧ t.2 = tapes ∧
      ∃ next : SchedulerPassInvariant regs prepass childPC bits 1 floor rows scan edits t.1,
        next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot ∧
        SchedulerAdministrativeFrame s.machine t.1.machine ∧ t.1.machine.nr 63 = 2) ∧
  (∀ {pieces samplers : List PieceBatch}
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers) (edits : List PieceEdit)
    {next : List ExpanderPiece} (valid : applyPieceEdits (pieces.map PieceBatch.checkpoint) edits = some next),
    applyPieceEdits (samplers.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches samplers).map PieceBatch.checkpoint)) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P gatePre gatePost : OnlineProgram) (regs : List (Bool × ℕ))
    (normalize prepass childPC bits floor slots limit n m T strength maxBirth : ℕ)
    (ε C φ η : ℝ) (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (frame : Snapshot) (later : List Snapshot)
    (pieces samplers : List PieceBatch) (edits : List PieceEdit)
    (layout : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalize prepass)]++gatePost)
    (ready : SchedulerPassInvariant regs gatePre.length childPC bits 1 floor frame.H
      ⟨frameRecordCount edits,fun _ => 0,samplers⟩ edits s)
    (decoded : decodeEdits frame.H.length frame.H = some edits) (tag : s.machine.nr 63 = 2)
    (certified : ValidDecompositionTrace C φ n m (pieces.map PieceBatch.checkpoint) (frame::later))
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (banks : BernsteinReplayMemory false limit s.machine s.machine),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[2] (s,tapes)
    ∃ next : SchedulerPassInvariant regs prepass childPC bits 1 floor frame.H
        ⟨frameRecordCount edits,fun _ => 0,samplers⟩ edits t.1,
      t.1 = {s with machine := t.1.machine,work := s.work+2} ∧ t.2 = tapes ∧
      BernsteinSamplerArchive strength maxBirth slots B η next.pieces t.2 authority ∧
      BernsteinReplayMemory false limit s.machine t.1.machine ∧
      applyPieceEdits (samplers.map PieceBatch.checkpoint) edits =
        some ((edits.foldl advancePieceBatches samplers).map PieceBatch.checkpoint) ∧
      ValidDecomposition C φ n m frame.G ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) ∧
      ValidDecompositionTrace C φ n m ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) later ∧
      List.Forall₂ SamplerMatchesPiece (edits.foldl advancePieceBatches pieces) (edits.foldl advancePieceBatches samplers) ∧
      SchedulerAdministrativeFrame s.machine t.1.machine ∧ t.1.machine.nr 63 = 2 ∧
      next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P gatePre gatePost : OnlineProgram) (regs : List (Bool × ℕ))
    (normalize prepass childPC bits floor slots limit n m T strength maxBirth absolute : ℕ)
    (ε C φ η : ℝ) (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes full : Fin (slots+1) → BucketTape)
    (frame : Snapshot) (later : List Snapshot) (pieces samplers : List PieceBatch) (edits : List PieceEdit)
    (layout : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalize prepass)]++gatePost)
    (ready : SchedulerPassInvariant regs gatePre.length childPC bits 1 floor frame.H
      ⟨frameRecordCount edits,fun _ => 0,samplers⟩ edits s)
    (decoded : decodeEdits frame.H.length frame.H = some edits) (tag : s.machine.nr 63 = 2)
    (certified : ValidDecompositionTrace C φ n m (pieces.map PieceBatch.checkpoint) (frame::later))
    (matching : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (banks : BernsteinReplayMemory false limit s.machine s.machine)
    (position : BernsteinCheckpointTime P slots n m T ε G S full absolute (s,tapes)),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[2] (s,tapes)
    ∃ next : SchedulerPassInvariant regs prepass childPC bits 1 floor frame.H
        ⟨frameRecordCount edits,fun _ => 0,samplers⟩ edits t.1,
      BernsteinCheckpointTime P slots n m T ε G S full (2+absolute) t ∧
      t.1.outputs = s.outputs ∧ t.1.G = s.G ∧ t.1.work = s.work+2 ∧ t.2 = tapes ∧
      BernsteinSamplerArchive strength maxBirth slots B η next.pieces t.2 authority ∧
      BernsteinReplayMemory false limit s.machine t.1.machine ∧
      applyPieceEdits (samplers.map PieceBatch.checkpoint) edits =
        some ((edits.foldl advancePieceBatches samplers).map PieceBatch.checkpoint) ∧
      ValidDecomposition C φ n m frame.G ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) ∧
      ValidDecompositionTrace C φ n m ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) later ∧
      List.Forall₂ SamplerMatchesPiece (edits.foldl advancePieceBatches pieces) (edits.foldl advancePieceBatches samplers) ∧
      SchedulerAdministrativeFrame s.machine t.1.machine ∧ t.1.machine.nr 63 = 2 ∧
      next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot) ∧
  (∀ {P pre post : OnlineProgram} {normalize prepass slots n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape} {«protected» : List ℕ}
    (ω : BucketTape)
    (layout : P = pre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalize prepass)]++post)
    (atGate : s.machine.pc = pre.length) (running : s.done = false) (live : s.machine.halted = false)
    (first : pre.length ∉ «protected») (second : pre.length+1 ∉ «protected»),
    BernsteinQuiet P slots n m T ε G S (s,unread) 2 «protected») ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (gate erase birth childPC bits floor slots limit n m T strength maxBirth birthRate eraseRate : ℕ)
    (ε η : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (edits : List PieceEdit) (batches : List PieceBatch)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (origin : ArithmeticState)
    (baseRecords baseWork inputBase : ℕ)
    (scanBlock : P = scanPre++(schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core++scanPost)
    (retireBlock : P = retirePre++schedulerRetireCode retirePre.length scanPre.length++retirePost)
    (replayBlock : P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birth).map .core++replayPost)
    (coordinator : ℕ) (scanAbove : coordinator ≤ scanPre.length)
    (retireAbove : coordinator ≤ retirePre.length) (replayAbove : coordinator ≤ replayPre.length)
    («protected» : List ℕ)
    (protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length gate erase birth).length)
    (fits : 1 < 2^bits) (decoded : decodeEdits rows.length rows = some edits)
    (valid : applyPieceEdits (batches.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (memory : BernsteinReplayMemory false limit origin s.machine)
    (allocation : s.machine.nr 59+edits.countP PieceEdit.creates ≤ limit)
    (Keep : InteractionState → (Fin (slots+1) → BucketTape) → Prop)
    (keepInitially : Keep s tapes)
    (keepAdmin : ∀ q unread ticks, Keep q unread → 3*q.machine.nm 0 < 8*2^bits →
      let r := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      r.history.2.2 = q.history.2.2 → SchedulerAdministrativeFrame q.machine r.machine →
      (∀ i < ticks, coordinator ≤ ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc) → Keep r unread)
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (observeInitially : Observe s ready.pieces tapes)
    (observeAdmin : ∀ q unread ticks {before after : List PieceBatch}
      (old : SchedulerLiveLedger regs before q.machine),
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerLiveLedger regs after t.machine,
      Observe q old unread → 3*q.machine.nm 0 < 8*2^bits →
      q.machine.nr 2 = bits → q.machine.nr 56 = floor → q.machine.nr 57 = 8*2^bits →
      t.history.2.2 = q.history.2.2 → SchedulerAdministrativeFrame q.machine t.machine →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      Observe t next unread)
    (Lifetime : ∀ {pieces : List PieceBatch} {q : ArithmeticState},
      SchedulerLiveLedger regs pieces q → List ChildWorkAccount → Prop)
    (lifetimeAdmin : ∀ {before after : List PieceBatch} {q r : ArithmeticState}
      (old : SchedulerLiveLedger regs before q) (next : SchedulerLiveLedger regs after r) entries,
      r.nr 59 = q.nr 59 →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      Lifetime old entries → Lifetime next entries)
    (initialAccount : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase 0 0 s.machine)
    (initialLifetime : Lifetime ready.pieces initialAccount.charge.charge.accounts)
    (arenaFloor : floor = 32*2^bits) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (arenaRegisters : ∀ q unread, Keep q unread → q.machine.nr 57 = 8*2^bits ∧ q.machine.nr 41 = 8*2^bits)
    (create : ∀ scan key parents edges rest q unread records spent
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) q),
      .create key parents edges ∈ edits →
      BernsteinReplayEdits scan (.create key parents edges::rest) (edits.foldl advancePieceBatches batches) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory false limit origin q.machine → Keep q unread → Observe q state.pieces unread →
      q.machine.nr 59+(.create key parents edges::rest).countP PieceEdit.creates ≤ limit →
      .remove key ∉ rest →
      records+pieceEditRecords (.create key parents edges) ≤ frameRecordCount edits →
      ∀ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase records spent q.machine,
      Lifetime state.pieces account.charge.charge.accounts →
      Nonempty (Bernstein59EditReceipt (authority := authority) P regs replayPre.length childPC
        bits floor slots limit n m T strength maxBirth birthRate eraseRate ε η B G rows S origin Keep Observe Lifetime
        baseRecords baseWork inputBase records spent scan (.create key parents edges) rest q unread))
    (delete : ∀ scan key id rest q unread records spent
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge key id::rest) q),
      .eraseEdge key id ∈ edits →
      BernsteinReplayEdits scan (.eraseEdge key id::rest) (edits.foldl advancePieceBatches batches) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory false limit origin q.machine → Keep q unread → Observe q state.pieces unread →
      q.machine.nr 59+(.eraseEdge key id::rest).countP PieceEdit.creates ≤ limit →
      .remove key ∉ rest →
      ∀ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase records spent q.machine,
      Lifetime state.pieces account.charge.charge.accounts →
      Nonempty (Bernstein59EditReceipt (authority := authority) P regs replayPre.length childPC
        bits floor slots limit n m T strength maxBirth birthRate eraseRate ε η B G rows S origin Keep Observe Lifetime
        baseRecords baseWork inputBase records spent scan (.eraseEdge key id) rest q unread)),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ finished : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          ⟨0,fun _ => 0,edits.foldl advancePieceBatches batches⟩ [] t.1,
        BernsteinSamplerArchive strength maxBirth slots B η finished.pieces t.2 authority ∧
        BernsteinReplayMemory false limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧ ∃ administrative active,
          t.1.work = s.work+administrative+active ∧
          administrative ≤ (28*bits+158)*edits.length+(8*bits+75)*ready.pieces.retirementRows edits+(8*bits+25) ∧
          (∃ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
            (frameRecordCount edits) active t.1.machine, Lifetime finished.pieces account.charge.charge.accounts) ∧
          Observe t.1 finished.pieces t.2) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (reach : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (running : s.done = false),
    s.outputs.length < T+1) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth resume bits floor slots n m T maxBirth strength childPC : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (ω : BucketTape)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s unread authority)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    («protected» : List ℕ)
    (replayOutside : ∀ pc ∈ «protected», pc < replayPre.length ∨
      replayPre.length+(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).length ≤ pc)
    (gateOutside : ∀ pc ∈ «protected», pc < gatePre.length ∨ gatePre.length+2 ≤ pc)
    (restoreOutside : ∀ pc ∈ «protected», pc < restorePre.length ∨
      restorePre.length+(schedulerInitialRestoreCode restorePre.length publishPre.length).length ≤ pc)
    (publishOutside : publishPre.length ∉ «protected»),
    BernsteinQuiet P slots n m T ε G S (s,unread) (bernsteinReplayExitTicks s.machine+1) «protected») ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth resume bits floor slots n m T maxBirth strength childPC pieceEntry : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (ω : BucketTape)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s unread authority)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (replayAbove : pieceEntry+1 ≤ replayPre.length) (gateAbove : pieceEntry+1 ≤ gatePre.length)
    (restoreAbove : pieceEntry+1 ≤ restorePre.length) (publishAbove : pieceEntry+1 ≤ publishPre.length),
    BernsteinQuiet P slots n m T ε G S (s,unread) (bernsteinReplayExitTicks s.machine+1) [pieceEntry]) ∧
  (∀ {P decomposer : OnlineProgram} {entry pieceEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate time ticks : ℕ}
    {C φ ε : ℝ} {samplerBounds : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {forbidden : List ℕ}
    {first frame : Snapshot} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (prior : BernsteinReplayReach P slots pieceEntry n m T ε G S full time s unread)
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden)
    («protected» : pieceEntry ∈ forbidden),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    s.machine.nr 59 ≤ t.1.machine.nr 59 →
    Nonempty (BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth
      strength limit rootRate adminRate birthRate eraseRate G S strategy tape full first frame t.1 t.2 authority) →
    Nonempty (BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth
      strength limit rootRate adminRate birthRate eraseRate G S strategy tape full first frame t.1 t.2 authority) ∧
      ∃ finalTime, BernsteinReplayReach P slots pieceEntry n m T ε G S full finalTime t.1 t.2) :=
  ⟨@bernsteinGuardAddresses_length,
    @bernsteinGuardAddresses_append,
    @bernsteinGuardAddresses_keep,
    @bernsteinGuardAddresses_transfer,
    @bernsteinUpdateReport_enter,
    @SamplerMatchesPiece.valid_edits,
    @bernsteinUpdateFrame_prepare,
    @bernstein59_enter_update_pass,
    @bernstein59_update_gate_quiet,
    @bernstein59_execute_later_frame,
    @BernsteinReplayReach.output_horizon,
    @BernsteinReplayExit.publication_quiet_at,
    @BernsteinReplayExit.publication_quiet,
    @bernstein59_after_publication_carry⟩

#print axioms solution
