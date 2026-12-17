-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_runtime_carry_specifications
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-17T00:03:25.98915+00:00
-- url     : https://prove2.me/submissions/64b35542-6cf8-427f-8764-4a50d731efa9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f2.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerRuntimeCarryBatch
import Theorems.hex_8a.hex_75.Thm_AdaptiveRefresh_Main_Reduction_scheduler_checkpoint_specifications
import Theorems.hex_f5.hex_59.Thm_AdaptiveRefresh_Main_Reduction_scheduler_replay_frame_batch_specifications
import Theorems.hex_ec.hex_c6.Thm_AdaptiveRefresh_Main_Reduction_scheduler_calibration_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_30.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_boundaries_specifications
import Theorems.hex_7a.hex_a9.Thm_AdaptiveRefresh_Main_Reduction_scheduler_installed_runs_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_aa.hex_3a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initialized_layout_specifications
import Theorems.hex_84.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_report_placement

set_option linter.unusedVariables false

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction



open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts

private theorem scheduler_sampler_geometry_specifications : ((∀ {before middle after buffer : ArithmeticState}
    (floor : middle.nr 56 = before.nr 56)
    (rootAboveOutput : 3*before.nm 0 < metadataHead (atContext before 1))
    (rootNatural : 0 < buffer.nr 19) (rootReal : 0 < buffer.nr 20)
    (rootCells : ∀ i < before.nr 56,
      (i < metadataHead (atContext before 1) ∨ metadataHead (atContext before 1)+9 ≤ i) →
      (i < buffer.nr 19 ∨ buffer.nr 19+4 ≤ i) → i ≠ buffer.nr 20 →
      middle.nm i = before.nm i ∧ middle.rm i = before.rm i)
    (gateCells : ∀ i, 3*middle.nm 0 < i → i < middle.nr 56 →
      after.nm i = middle.nm i ∧ after.rm i = middle.rm i)
    (i : ℕ) (below : i < before.nr 56) (above : 3*before.nm 0 < i)
    (descriptor : i < metadataHead (atContext before 1) ∨ metadataHead (atContext before 1)+9 ≤ i)
    (natural : i < buffer.nr 19 ∨ buffer.nr 19+4 ≤ i)
    (real : i ≠ buffer.nr 20),
    after.nm i = before.nm i ∧ after.rm i = before.rm i) ∧
  (∀ {physicalFloor : ℕ} {rootBuffer : ArithmeticState} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s : ArithmeticState} {ledger : SchedulerLiveLedger regs batches s}
    (arena : BernsteinSamplerArena physicalFloor rootBuffer ledger)
    (a b : PieceBatch) (ha : a ∈ batches) (hb : b ∈ batches)
    (different : ledger.slot a.start.key ≠ ledger.slot b.start.key)
    {address : ℕ} (lo : arena.lower a.start.key ≤ address) (hi : address < arena.upper a.start.key),
    address < (ledger.buffers b.start.key).nr 19 ∨ (ledger.buffers b.start.key).nr 19+2 ≤ address) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {s : ArithmeticState} (ledger : SchedulerLiveLedger regs [] s),
    BernsteinSamplerGeometry child entry bits floor limit maxBirth η ledger) ∧
  (∀ {P resumePre resumePost decomposer child : OnlineProgram}
    {entry childEntry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    {ledger : SchedulerLiveLedger regs batches s}
    (geometry : BernsteinSamplerGeometry child childEntry bits floor limit maxBirth η ledger)
    (b : PieceBatch) (member : b ∈ batches)
    (childLocation : childEntry = entry+schedulerBodyLength decomposer)
    (layout : P = resumePre++(resumeDispatchCode resumePre.length
      (schedulerReturnTargets entry decomposer child)).map .core++resumePost)
    (width : s.nr 2 = bits) (descriptor : s.nr 57 = 8*2^bits)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits),
    let data := ledger.buffers b.start.key
    let target := schedulerChildEntry childEntry child (ledger.paused b.start.key).machine.pc
    (∃ before after : List ℕ, P = resumePre++(resumeDispatchCode resumePre.length (before++target::after)).map .core++resumePost ∧
      (∀ addr ∈ before, addr < target) ∧ before.length ≤ (schedulerReturnTargets entry decomposer child).length) ∧
    (∃ old, ChildInputArrays data b.start.parent.length b.start.live.length η b.start.live old) ∧
    data.nr 54 = target ∧ data.nr 17+data.nr 21 ≤ data.nr 19 ∧
    ChildArray data.nm (data.nr 19+4) b.start.parent.length b.start.parent ∧
    data.nr 19+4+b.start.parent.length ≤ floor ∧ 3*(limit*maxBirth+1) < data.nr 19 ∧
    (∀ a ∈ batches, 3*(limit*maxBirth+1) < metadataHead (atContext s (ledger.slot a.start.key)) ∧
      metadataHead (atContext s (ledger.slot a.start.key))+9 ≤ data.nr 19)) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (buffer : next.buffers b.start.key = old.buffers b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key) (cursor : s.nr 58 ≤ t.nr 58),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth lower upper : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key)
    (sameFloor : t.nr 56 = s.nr 56) (sameDescriptor : t.nr 57 = s.nr 57)
    (cursor : s.nr 58 ≤ t.nr 58)
    (descriptor : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot b.start.key))+i) =
        s.nm (metadataHead (atContext s (old.slot b.start.key))+i))
    (starts : ∀ j, 17 ≤ j → j ≤ 20 → lower ≤ (old.buffers b.start.key).nr j)
    (ends : ∀ j, 17 ≤ j → j ≤ 20 →
      (old.buffers b.start.key).nr j+(old.buffers b.start.key).nr (j+4) ≤ upper)
    (labelsEnd : (old.buffers b.start.key).nr 19+4+b.start.parent.length ≤ upper)
    (arrays : ∀ i, lower ≤ i → i < upper → t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth lower : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key)
    (floorAt : s.nr 56 = floor) (sameFloor : t.nr 56 = s.nr 56) (sameDescriptor : t.nr 57 = s.nr 57)
    (cursor : s.nr 58 ≤ t.nr 58)
    (descriptor : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot b.start.key))+i) =
      s.nm (metadataHead (atContext s (old.slot b.start.key))+i))
    (starts : ∀ j, 17 ≤ j → j ≤ 20 → lower ≤ (old.buffers b.start.key).nr j)
    (arrays : ∀ i, lower ≤ i → i < s.nr 56 → t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key)
    (floorAt : s.nr 56 = floor) (sameFloor : t.nr 56 = s.nr 56) (sameDescriptor : t.nr 57 = s.nr 57)
    (cursor : s.nr 58 ≤ t.nr 58)
    (metadataRoom : metadataHead (atContext s (old.slot b.start.key))+9 ≤ s.nr 56)
    (arrays : ∀ i < s.nr 56, t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b) ∧
  (∀ {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    (a b : PieceBatch) (prior : a ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot a.start.key)
    (sameDescriptor : t.nr 57 = s.nr 57)
    (words : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot a.start.key))+i) =
      s.nm (metadataHead (atContext s (old.slot a.start.key))+i)),
    ∀ j, 17 ≤ j → j ≤ 24 → (next.buffers b.start.key).nr j = (old.buffers a.start.key).nr j)) :=
  scheduler_checkpoint_specifications.2.2.2.2.2.2.1

private theorem scheduler_visit_observation_specifications : ((∀ {P : OnlineProgram} {slots decomposition piece n m T time mount callback lo hi ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)}
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread))
    (visit : SchedulerPrivateVisit (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi slot.val ticks)
    (rootOutside : decomposition < lo ∨ hi ≤ decomposition) (pieceOutside : piece < lo ∨ hi ≤ piece)
    (callbackAt : callback = decomposition ∨ callback = piece),
    let monitored i := bernsteinMonitorAt P slots decomposition piece n m T ε G S full i
    let before := (monitored (mount+time)).1.2
    (monitored (visit.index+1+time)).1.2 = Function.update before slot (before slot+1)) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (slot : Fin (slots+1))
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi slot.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback,resume])
    (rootBefore : decomposition < callback) (nativeBefore : hi ≤ resume) (returnBefore : endAt ≤ resume)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (nativeContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = slot.val),
    let state i := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
    (∀ i < ticks, (state i ∈ schedulerPauseEvent decomposition callback ∨
      state i ∈ schedulerDrawStates P ∨ state i ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots (state i))) →
      schedulerActiveSlot slots (state i) = slot) ∧
    (∀ i < ticks, (state i).machine.pc ≠ resume)) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (selected : Fin (slots+1))
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi selected.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback])
    (delivery : ∀ i < mount,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      q.machine.pc = resume → q.machine.nr 1 = selected.val)
    (rootBefore : decomposition < callback) (nativeBefore : hi ≤ resume) (returnBefore : endAt ≤ resume)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (nativeContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = selected.val),
    ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      (q ∈ schedulerPauseEvent decomposition callback ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) → schedulerActiveSlot slots q = selected) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {regs : List (Bool × ℕ)} {before after : List PieceBatch}
    {prior : SchedulerLiveLedger regs before s.machine} {root selected : Fin (slots+1)} {history : History}
    (children : BernsteinLedgerObservation P slots decomposition callback resume n m T ε G S full s prior unread)
    (parked : BernsteinSlotObservation P slots decomposition callback resume n m T ε G S full
      root history children.time)
    (different : root ≠ selected)
    (returned : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine)
    (retained : ∀ b ∈ after, returned.slot b.start.key ≠ selected.val → ∃ a ∈ before,
      returned.slot b.start.key = prior.slot a.start.key ∧
        (returned.paused b.start.key).history = (prior.paused a.start.key).history)
    (updated : ∀ b ∈ after, returned.slot b.start.key = selected.val →
        BernsteinSlotObservation P slots decomposition callback resume n m T ε G S full
          selected (returned.paused b.start.key).history (ticks+children.time))
    (allocation : s.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59)
    (active : selected.val <
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59)
    (scope : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      (q ∈ schedulerPauseEvent decomposition callback ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) → schedulerActiveSlot slots q = selected),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinPublicObservations P slots decomposition callback resume n m T ε G S full
      t.1 returned t.2 root history) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T strength maxBirth : ℕ}
    {ε η : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : ArithmeticState} {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {ledger : SchedulerLiveLedger regs batches s}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ledger unread
      (some (bernsteinSamplerAuthority P slots decomposition callback resume n m T ε G S full)))
    (b : PieceBatch) (member : b ∈ batches) (chosen : Fin (slots+1))
    (atSlot : ledger.slot b.start.key = chosen.val),
    childYieldCount (ledger.paused b.start.key).history = (ledger.paused b.start.key).outputs.length ∧
      ∀ i < (ledger.paused b.start.key).history.2.2.length,
        full chosen i = replayTape (ledger.paused b.start.key).history i) ∧
  (∀ {P lead tail child : OnlineProgram} {slots callback n m T mount selected ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (layout : P = compiledSchedulerChild lead callback child tail)
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1)
      mount callback lead.length (schedulerChildEntry lead.length child child.length) selected ticks)
    (mounted : ((bernsteinRoutedStep slots P n m T ε G S)^[mount] start).1.machine.nr 1 = selected),
    ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1.machine.nr 1 = selected)) :=
  scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem scheduler_delivery_certificate_specifications : ((∀ {P : OnlineProgram} {slots decomposition piece resume n m T callback parked : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)} {history : History}
    (position : BernsteinCheckpointTime P slots n m T ε G S full (callback+1) (s,unread))
    (increase : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full callback).1.2 slot <
      childYieldCount history)
    (count : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (parked+(callback+1))).1.2 slot =
      childYieldCount history)
    (draws : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (parked+(callback+1))).2 slot =
      history.2.2.length)
    (transcript : ∀ i < history.2.2.length, full slot i = replayTape history i)
    (noDelivery : ∀ i < parked,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1 ∉ schedulerLiveEntry slots resume slot),
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full
      slot history (parked+(callback+1))) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T callback elapsed : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {history : History}
    (before : ∀ i < callback,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1 ∉
        schedulerPauseEvent decomposition piece)
    (whereAt : let q := ((bernsteinRoutedStep slots P n m T ε G S)^[callback]
      (({G := G} : InteractionState),full)).1
      q.machine.pc = decomposition ∨ q.machine.pc = piece)
    (who : (((bernsteinRoutedStep slots P n m T ε G S)^[callback]
      (({G := G} : InteractionState),full)).1.machine.nr 1) = slot.val)
    (first : childYieldCount history = 1)
    (after : let step := bernsteinRoutedStep slots P n m T ε G S
      let start := step^[callback+1] (({G := G} : InteractionState),full)
      ∀ i < elapsed, (step^[i] start).1 ∉ schedulerPauseEvent decomposition piece)
    (noDelivery : let step := bernsteinRoutedStep slots P n m T ε G S
      let start := step^[callback+1] (({G := G} : InteractionState),full)
      ∀ i < elapsed, (step^[i] start).1 ∉ schedulerLiveEntry slots resume slot)
    (draws : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (elapsed+(callback+1))).2 slot =
      history.2.2.length)
    (transcript : ∀ i < history.2.2.length, full slot i = replayTape history i),
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history
      (elapsed+(callback+1))) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T mount returnAt ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (selected : Fin (slots+1))
    (setup : BernsteinQuiet P slots n m T ε G S start mount [decomposition,piece,resume])
    (ordered : mount ≤ returnAt) (within : returnAt ≤ ticks)
    (native : ∀ i, mount ≤ i → i < returnAt →
      schedulerActiveSlot slots ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1 = selected)
    (tail : BernsteinQuiet P slots n m T ε G S
      ((bernsteinRoutedStep slots P n m T ε G S)^[returnAt] start) (ticks-returnAt)
      [decomposition,piece,resume]),
    ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) →
        schedulerActiveSlot slots q = selected) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {after : InteractionState} {counts : Fin (slots+1) → ℕ}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (receipt : let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
      let seen := (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2
      counter^[ticks] (s,seen) = (after,counts)),
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).2 = counts) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield),
    let current := interaction P n m 0 T ε G decremental strategy tape tick
    let paused := pausedYield P n m 0 T ε G decremental tape current
    ∀ i < paused.history.2.2.length, tape i = replayTape paused.history i) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (ticks : ℕ),
    let s := interaction P n m 0 T ε G decremental strategy tape ticks
    s.done = false → s.machine.halted = false → RecordedUpdatePrefix s.outputs.length s.history.1) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield),
    let native := interaction P n m 0 T ε G decremental strategy tape tick
    let parked := pausedYield P n m 0 T ε G decremental tape native
    childYieldCount parked.history = parked.outputs.length) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield)
    (one : (pausedYield P n m 0 T ε G decremental tape
      (interaction P n m 0 T ε G decremental strategy tape tick)).outputs.length = 1),
    childYieldCount (pausedYield P n m 0 T ε G decremental tape
      (interaction P n m 0 T ε G decremental strategy tape tick)).history = 1)) :=
  scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.1

private theorem BernsteinSamplerInput.transport_ranges : (∀ {child : OnlineProgram} {entry bits floor limit maxBirth lower : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key)
    (floorAt : s.nr 56 = floor) (sameFloor : t.nr 56 = s.nr 56) (sameDescriptor : t.nr 57 = s.nr 57)
    (cursor : s.nr 58 ≤ t.nr 58)
    (descriptor : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot b.start.key))+i) =
      s.nm (metadataHead (atContext s (old.slot b.start.key))+i))
    (starts : ∀ j, 17 ≤ j → j ≤ 20 → lower ≤ (old.buffers b.start.key).nr j)
    (arrays : ∀ i, lower ≤ i → i < s.nr 56 → t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b) :=
  scheduler_sampler_geometry_specifications.2.2.2.2.2.2.1

private theorem BernsteinSamplerInput.transport_region : (∀ {child : OnlineProgram} {entry bits floor limit maxBirth lower upper : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key)
    (sameFloor : t.nr 56 = s.nr 56) (sameDescriptor : t.nr 57 = s.nr 57)
    (cursor : s.nr 58 ≤ t.nr 58)
    (descriptor : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot b.start.key))+i) =
        s.nm (metadataHead (atContext s (old.slot b.start.key))+i))
    (starts : ∀ j, 17 ≤ j → j ≤ 20 → lower ≤ (old.buffers b.start.key).nr j)
    (ends : ∀ j, 17 ≤ j → j ≤ 20 →
      (old.buffers b.start.key).nr j+(old.buffers b.start.key).nr (j+4) ≤ upper)
    (labelsEnd : (old.buffers b.start.key).nr 19+4+b.start.parent.length ≤ upper)
    (arrays : ∀ i, lower ≤ i → i < upper → t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b) :=
  scheduler_sampler_geometry_specifications.2.2.2.2.2.1

private theorem SchedulerLiveLedger.retained_input_registers : (∀ {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    (a b : PieceBatch) (prior : a ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot a.start.key)
    (sameDescriptor : t.nr 57 = s.nr 57)
    (words : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot a.start.key))+i) =
      s.nm (metadataHead (atContext s (old.slot a.start.key))+i)),
    ∀ j, 17 ≤ j → j ≤ 24 → (next.buffers b.start.key).nr j = (old.buffers a.start.key).nr j) :=
  scheduler_sampler_geometry_specifications.2.2.2.2.2.2.2.2

private theorem SchedulerPrivateVisit.context_of_layout : (∀ {P lead tail child : OnlineProgram} {slots callback n m T mount selected ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (layout : P = compiledSchedulerChild lead callback child tail)
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1)
      mount callback lead.length (schedulerChildEntry lead.length child child.length) selected ticks)
    (mounted : ((bernsteinRoutedStep slots P n m T ε G S)^[mount] start).1.machine.nr 1 = selected),
    ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1.machine.nr 1 = selected) :=
  scheduler_visit_observation_specifications.2.2.2.2.2

private theorem bernsteinParkedTape : (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield),
    let current := interaction P n m 0 T ε G decremental strategy tape tick
    let paused := pausedYield P n m 0 T ε G decremental tape current
    ∀ i < paused.history.2.2.length, tape i = replayTape paused.history i) :=
  scheduler_delivery_certificate_specifications.2.2.2.2.1

private theorem bernsteinParked_ordinal : (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield),
    let native := interaction P n m 0 T ε G decremental strategy tape tick
    let parked := pausedYield P n m 0 T ε G decremental tape native
    childYieldCount parked.history = parked.outputs.length) :=
  scheduler_delivery_certificate_specifications.2.2.2.2.2.2.1

private theorem schedulerPadded_calibration : (∀ {P pre post : OnlineProgram} {code : ℕ → OnlineProgram}
    {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (layout : P = pre ++ code pre.length ++ post)
    (checked : ∀ inst ∈ code pre.length, ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op)
    (running : s.done = false)
    (localRun : ∀ padding : OnlineProgram, padding.length = pre.length →
      let q := (onlineStep (padding ++ code padding.length) n m 0 T ε G false S ω)^[ticks] s
      q = {s with machine := q.machine, work := s.work+ticks} ∧ q.machine.halted = false),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine) :=
  scheduler_calibration_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem schedulerReplay_calibration_instruction : (∀ (base finish erase birth : ℕ),
    ∀ op ∈ schedulerFrameReplayCode base finish erase birth, SchedulerCalibrationInstruction op) :=
  scheduler_calibration_specifications.2.2.2.2.2.2.2.2.1

private theorem scheduler_replay_edit_specifications : ((∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (key : ℕ) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.remove key::rest) s)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k (.remove key::rest)),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    ∃ ticks ≤ 8*bits+56,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      SchedulerFrameCursor pre.length childPC bits root floor rows rest t ∧
      (∀ k, t.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k rest) ∧
      t.machine.nm = (if lastRemovalRank key (.remove key::rest) = frameRecordCount (.remove key::rest) then
        Function.update s.machine.nm (frameRemovalAddress bits floor key) 0 else s.machine.nm) ∧
      t.machine.rm = s.machine.rm ∧ t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
      t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (key : ℕ) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k (.create key parents edges::rest))
    (later : PieceEdit.remove key ∈ rest),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 8*bits+62
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    SchedulerFrameCursor pre.length childPC bits root floor rows rest t ∧
    (∀ k, t.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k rest) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key : ℕ)
    (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+48
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = birth ∧ t.machine.halted = false ∧
    SchedulerBirthPayload t.machine parents edges ∧ t.machine.nr 27 = key ∧
    t.machine.nr 60 = frameRecordCount rest ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = root ∧ t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧
    t.machine.nr 12 = 2*2^bits ∧
    t.machine.nr 28 + (parents.length+edges.length)*(3*t.machine.nr 12) =
      physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key id : ℕ)
    (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.eraseEdge key id::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+38
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = erase ∧ t.machine.halted = false ∧
    t.machine.nr 27 = key ∧ t.machine.nr 15 = id ∧ t.machine.nr 60 = frameRecordCount rest ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([1,2,12,38,41,56,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j))) :=
  scheduler_replay_frame_batch_specifications.2.2.2.2.2.2.2.1

private theorem schedulerReplay_prepareBirth : (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key : ℕ)
    (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+48
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = birth ∧ t.machine.halted = false ∧
    SchedulerBirthPayload t.machine parents edges ∧ t.machine.nr 27 = key ∧
    t.machine.nr 60 = frameRecordCount rest ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = root ∧ t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧
    t.machine.nr 12 = 2*2^bits ∧
    t.machine.nr 28 + (parents.length+edges.length)*(3*t.machine.nr 12) =
      physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j)) :=
  scheduler_replay_edit_specifications.2.2.1

private theorem deliver_empty_message : (∀ (n m b : ℕ) (dec : Bool) (G : Graph),
    deliver n m b dec G ([], []) = none) :=
  scheduler_yield_guard_specifications.1

private theorem installedRootBuffer_data
    {decomposer : OnlineProgram} {entry other n m : ℕ} {regs : List (Bool × ℕ)}
    {φ : ℝ} {G : Graph} {s root : ArithmeticState}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G s root) (same : entry = other) :
    (installedRootBuffer saved same).buffer = saved.buffer := by
  subst other
  rfl

private theorem sourceYield_pc_le
    {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph}
    {strategy : Strategy} {tape : BucketTape} {parked : InteractionState}
    (source : BernsteinSourceYield P n m T φ G strategy tape parked) :
    parked.machine.pc ≤ P.length := by
  let before := interaction P n m 0 T φ G false strategy tape source.tick
  have fetched : P[before.machine.pc]? = some .yield := source.live.2.2
  have inside : before.machine.pc < P.length := by
    by_contra! outside
    rw [List.getElem?_eq_none outside] at fetched
    contradiction
  have next : (pausedYield P n m 0 T φ G false tape before).machine.pc = before.machine.pc+1 := by
    have running : before.done = false := source.live.1
    have live : before.machine.halted = false := source.live.2.1
    simp [pausedYield,onlineStep,running,live,fetched,deliver_empty_message]
  rw [source.parkedState]
  change (pausedYield P n m 0 T φ G false tape before).machine.pc ≤ _
  rw [next]
  exact inside

private theorem sourceYield_history
    {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph}
    {strategy : Strategy} {tape : BucketTape} {parked : InteractionState}
    (source : BernsteinSourceYield P n m T φ G strategy tape parked) :
    childYieldCount parked.history = parked.outputs.length ∧
      ∀ i < parked.history.2.2.length, tape i = replayTape parked.history i := by
  rw [source.parkedState]
  exact ⟨bernsteinParked_ordinal P n m T φ G false strategy tape source.tick
    source.live.1 source.live.2.1 source.live.2.2,
    bernsteinParkedTape P n m T φ G false strategy tape source.tick
      source.live.1 source.live.2.1 source.live.2.2⟩

private theorem sourceYield_snapshot_work_le
    {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph}
    {strategy : Strategy} {tape : BucketTape} {parked : InteractionState}
    (source : BernsteinSourceYield P n m T φ G strategy tape parked)
    (frame : Snapshot) (member : frame ∈ parked.outputs) :
    frame.work ≤ parked.work := by
  let bounded (state : InteractionState) : Prop := ∀ frame ∈ state.outputs, frame.work ≤ state.work
  have advance (reply : Strategy) (state : InteractionState) (prior : bounded state) :
      bounded (onlineStep P n m 0 T φ G false reply tape state) := by
    have carry : ∀ frame ∈ state.outputs, frame.work ≤ state.work+1 :=
      fun frame found => (prior frame found).trans (Nat.le_succ _)
    have append : ∀ frame ∈ state.outputs++[⟨state.G,readOutput state.machine,state.work+1⟩],
        frame.work ≤ state.work+1 := by
      intro frame found
      rcases List.mem_append.mp found with before | now
      · exact carry frame before
      · rw [List.mem_singleton.mp now]
    unfold bounded onlineStep
    dsimp only
    split
    · exact prior
    · split <;> first
      | exact carry
      | split <;> first
        | exact append
        | split <;> exact append
  have clock (i : ℕ) : bounded (interaction P n m 0 T φ G false strategy tape i) := by
    induction i with
    | zero => exact fun frame found => (List.not_mem_nil found).elim
    | succ i prior =>
      change bounded ((onlineStep P n m 0 T φ G false strategy tape)^[i+1] {G := G})
      rw [Function.iterate_succ_apply']
      exact advance strategy _ prior
  have paused := advance (fun _ => ([],[])) _ (clock source.tick)
  change bounded (pausedYield P n m 0 T φ G false tape (interaction P n m 0 T φ G false strategy tape source.tick)) at paused
  rw [← source.parkedState] at paused
  exact paused frame member

private theorem schedulerBirthHeader_calibration
    {P pre post : OnlineProgram} {finish erase birth childPC bits floor n m T key : ℕ}
    {ε : ℝ} {G rows edges : Graph} {parents : List ℕ} {rest : List PieceEdit}
    {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre++(schedulerFrameReplayCode pre.length finish erase birth).map .core++post)
    (ready : SchedulerFrameCursor pre.length childPC bits 1 floor rows (.create key parents edges::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (room : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor) :
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[4*bits+48] s).machine := by
  let code := fun base => (schedulerFrameReplayCode base finish erase birth).map OnlineInstruction.core
  refine schedulerPadded_calibration (code := code) layout ?_ ready.running ?_
  · intro inst member
    obtain ⟨op,found,rfl⟩ := List.mem_map.mp member
    exact ⟨op,rfl,schedulerReplay_calibration_instruction _ _ _ _ op found⟩
  · intro padding length
    have atPad : SchedulerFrameCursor padding.length childPC bits 1 floor rows (.create key parents edges::rest) s :=
      {ready with pc := ready.pc.trans length.symm}
    have run := schedulerReplay_prepareBirth padding [] finish erase birth childPC bits 1 floor
      n m T ε G S ω rows key parents edges rest s atPad clear room
    dsimp only at run
    rw [List.append_nil] at run
    exact ⟨run.1,run.2.2.1⟩

private theorem samplerMemory_administrative
    {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t buffer : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    (floorAt : floor = 32*2^bits) (width : s.nr 2 = bits)
    (offset : s.nr 56 = floor) (descriptorBase : s.nr 57 = 8*2^bits)
    (packed : 3*s.nm 0 < 8*2^bits) (rootAbove : 18*2^bits ≤ buffer.nr 17)
    (frame : SchedulerAdministrativeFrame s t)
    (geometry : BernsteinSamplerGeometry child entry bits floor limit maxBirth η old)
    (arena : Nonempty (BernsteinSamplerArena floor buffer old))
    (survives : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key) :
    BernsteinSamplerGeometry child entry bits floor limit maxBirth η next ∧
      Nonempty (BernsteinSamplerArena floor buffer next) := by
  have descriptorRoom (b : PieceBatch) (member : b ∈ before) :
      metadataHead (atContext s (old.slot b.start.key))+9 ≤ s.nr 56 := by
    have slotFits := (old.allocated b member).2.trans_le old.nextFits
    rw [width] at slotFits
    simp only [metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1),
      descriptorBase,offset,floorAt]
    omega
  have words (b : PieceBatch) (member : b ∈ before) (i : ℕ) (bound : i < 9) :
      t.nm (metadataHead (atContext s (old.slot b.start.key))+i) =
        s.nm (metadataHead (atContext s (old.slot b.start.key))+i) := by
    refine (frame.arrays _ ?_ (by have room := descriptorRoom b member; omega)).1
    simp only [metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1),
      descriptorBase]
    omega
  obtain ⟨arena⟩ := arena
  have rootEnd : 18*2^bits ≤ bernsteinRootInputEnd buffer 17 := by
    simp only [bernsteinRootInputEnd,show (17 : ℕ) ≤ 18 by decide,if_true]
    omega
  refine ⟨?_,⟨arena.retain frame.inputCursor.symm.le ?_⟩⟩
  · intro b member
    obtain ⟨prior,slot,paused⟩ := survives b member
    apply (geometry b prior).transport_ranges (lower := arena.lower b.start.key)
      prior member slot paused offset frame.offset frame.metadata frame.inputCursor.symm.le (words b prior)
    · exact fun j lo hi => ((arena.inside b prior).1 j lo hi).1
    · intro i above below
      have room := rootEnd.trans ((arena.reservedBefore b prior 17 (by decide) (by decide)).trans above)
      exact frame.arrays i (by omega) below
  · intro b member
    obtain ⟨prior,slot,_⟩ := survives b member
    exact ⟨b,prior,rfl,slot,rfl,old.retained_input_registers b b prior member slot frame.metadata (words b prior)⟩

private theorem installedSampler_context
    {P lead tail child : OnlineProgram} {slots callback mount entry selected ticks n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (layout : P = compiledSchedulerChild lead callback child tail) (entryAt : lead.length = entry)
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1)
      mount callback entry (schedulerChildEntry entry child child.length) selected ticks)
    (mounted : ((bernsteinRoutedStep slots P n m T ε G S)^[mount] start).1.machine.nr 1 = selected) :
    ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1.machine.nr 1 = selected := by
  subst entry
  exact SchedulerPrivateVisit.context_of_layout layout visit mounted

private theorem samplerInput_of_birth
    {child : OnlineProgram} {entry bits floor limit maxBirth base endAt key : ℕ}
    {η : ℝ} {parents : List ℕ} {edges : Graph} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s : ArithmeticState} {ledger : SchedulerLiveLedger regs batches s}
    (receipt : SchedulerParkedBirthInput child entry base endAt η parents edges
      (ledger.paused key) (ledger.buffers key))
    (baseFits : 18*2^bits ≤ base) (room : endAt ≤ floor) (allocated : endAt ≤ s.nr 58) :
    BernsteinSamplerInput child entry bits floor limit maxBirth η ledger
      (initialPieceBatch (newPiece key parents edges)) :=
  ⟨⟨([],[]),receipt.input⟩,receipt.resumePC,receipt.nativeFits,receipt.block.beforeUpdate,receipt.labels,
    receipt.block.labelEnd.trans room,baseFits.trans (receipt.block.arrays 19 (by decide) (by decide)).1,
    receipt.block.labelEnd.trans allocated⟩

private theorem samplerInput_retained_at_birth
    {child : OnlineProgram} {entry bits floor limit maxBirth allocation : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t rootBuffer : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (arena : BernsteinSamplerArena floor rootBuffer old)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key) (paused : next.paused b.start.key = old.paused b.start.key)
    (width : s.nr 2 = bits) (descriptor : s.nr 57 = 8*2^bits) (sameFloor : t.nr 56 = s.nr 56)
    (fits : s.nr 59 < 2^bits) (space : s.nr 58 ≤ s.nr 56) (base : 18*2^bits ≤ s.nr 58)
    (rootAbove : 18*2^bits ≤ rootBuffer.nr 17) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (frame : SchedulerPrivateArrays (3*(limit*maxBirth+1)) (s.nr 58) (s.nr 59) s t allocation) :
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b ∧
      ∀ j, 17 ≤ j → j ≤ 24 → (next.buffers b.start.key).nr j = (old.buffers b.start.key).nr j := by
  let oldSlot := old.slot b.start.key
  have slotEarlier : oldSlot < s.nr 59 := (old.allocated b prior).2
  have headEnd (ctx : ℕ) (ctxFits : ctx < 2^bits) :
      metadataHead (atContext s ctx)+9 ≤ 18*2^bits := by
    simp only [metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1),descriptor]
    omega
  have descriptorWords (i : ℕ) (bound : i < 9) :
      t.nm (metadataHead (atContext s oldSlot)+i) = s.nm (metadataHead (atContext s oldSlot)+i) := by
    let address := metadataHead (atContext s oldSlot)+i
    have high : 3*(limit*maxBirth+1) < address := by
      simp only [address,metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1),descriptor]
      omega
    have low : address < s.nr 58 := by
      have endpoint := (headEnd oldSlot (slotEarlier.trans fits)).trans base
      dsimp only [address]
      omega
    have outside : address < metadataHead (atContext s (s.nr 59)) := by
      simp only [address,metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1)]
      omega
    exact (frame.unchanged address high low (low.trans_le space) (Or.inl outside)).1
  have lower : 18*2^bits ≤ arena.lower b.start.key := by
    have rootEnd : 18*2^bits ≤ bernsteinRootInputEnd rootBuffer 17 := by
      simp only [bernsteinRootInputEnd,show (17 : ℕ) ≤ 18 by decide,if_true]
      omega
    exact rootEnd.trans (arena.reservedBefore b prior 17 (by decide) (by decide))
  have cursor : s.nr 58 ≤ t.nr 58 := frame.base.symm ▸ Nat.le_add_right _ _
  refine ⟨?_,old.retained_input_registers b b prior member slot frame.metadata descriptorWords⟩
  apply stable.transport_region (lower := arena.lower b.start.key) (upper := s.nr 58)
    prior member slot paused sameFloor frame.metadata cursor descriptorWords
  · exact fun j lo hi => ((arena.inside b prior).1 j lo hi).1
  · intro j lo hi
    exact ((arena.inside b prior).1 j lo hi).2.trans (arena.inside b prior).2.1
  · exact stable.labelAllocated
  · intro i above below
    exact frame.unchanged i (packed.trans_le (by have bound := lower.trans above; omega)) below
      (below.trans_le space) (Or.inr ((headEnd _ fits).trans (lower.trans above)))

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction



private theorem AdaptiveRefresh.Main.Reduction.scheduler_runtime_helper_specifications :
  (∀ {decomposer : OnlineProgram} {entry other n m : ℕ} {regs : List (Bool × ℕ)}
    {φ : ℝ} {G : Graph} {s root : ArithmeticState}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G s root) (same : entry = other),
    (installedRootBuffer saved same).buffer = saved.buffer) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph}
    {strategy : Strategy} {tape : BucketTape} {parked : InteractionState}
    (source : BernsteinSourceYield P n m T φ G strategy tape parked),
    parked.machine.pc ≤ P.length) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph}
    {strategy : Strategy} {tape : BucketTape} {parked : InteractionState}
    (source : BernsteinSourceYield P n m T φ G strategy tape parked),
    childYieldCount parked.history = parked.outputs.length ∧
      ∀ i < parked.history.2.2.length, tape i = replayTape parked.history i) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph}
    {strategy : Strategy} {tape : BucketTape} {parked : InteractionState}
    (source : BernsteinSourceYield P n m T φ G strategy tape parked)
    (frame : Snapshot) (member : frame ∈ parked.outputs),
    frame.work ≤ parked.work) ∧
  (∀ {P pre post : OnlineProgram} {finish erase birth childPC bits floor n m T key : ℕ}
    {ε : ℝ} {G rows edges : Graph} {parents : List ℕ} {rest : List PieceEdit}
    {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre++(schedulerFrameReplayCode pre.length finish erase birth).map .core++post)
    (ready : SchedulerFrameCursor pre.length childPC bits 1 floor rows (.create key parents edges::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (room : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[4*bits+48] s).machine) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t buffer : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    (floorAt : floor = 32*2^bits) (width : s.nr 2 = bits)
    (offset : s.nr 56 = floor) (descriptorBase : s.nr 57 = 8*2^bits)
    (packed : 3*s.nm 0 < 8*2^bits) (rootAbove : 18*2^bits ≤ buffer.nr 17)
    (frame : SchedulerAdministrativeFrame s t)
    (geometry : BernsteinSamplerGeometry child entry bits floor limit maxBirth η old)
    (arena : Nonempty (BernsteinSamplerArena floor buffer old))
    (survives : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key),
    BernsteinSamplerGeometry child entry bits floor limit maxBirth η next ∧
      Nonempty (BernsteinSamplerArena floor buffer next)) ∧
  (∀ {P lead tail child : OnlineProgram} {slots callback mount entry selected ticks n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (layout : P = compiledSchedulerChild lead callback child tail) (entryAt : lead.length = entry)
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1)
      mount callback entry (schedulerChildEntry entry child child.length) selected ticks)
    (mounted : ((bernsteinRoutedStep slots P n m T ε G S)^[mount] start).1.machine.nr 1 = selected),
    ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1.machine.nr 1 = selected) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth base endAt key : ℕ}
    {η : ℝ} {parents : List ℕ} {edges : Graph} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s : ArithmeticState} {ledger : SchedulerLiveLedger regs batches s}
    (receipt : SchedulerParkedBirthInput child entry base endAt η parents edges
      (ledger.paused key) (ledger.buffers key))
    (baseFits : 18*2^bits ≤ base) (room : endAt ≤ floor) (allocated : endAt ≤ s.nr 58),
    BernsteinSamplerInput child entry bits floor limit maxBirth η ledger
      (initialPieceBatch (newPiece key parents edges))) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth allocation : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t rootBuffer : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (arena : BernsteinSamplerArena floor rootBuffer old)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key) (paused : next.paused b.start.key = old.paused b.start.key)
    (width : s.nr 2 = bits) (descriptor : s.nr 57 = 8*2^bits) (sameFloor : t.nr 56 = s.nr 56)
    (fits : s.nr 59 < 2^bits) (space : s.nr 58 ≤ s.nr 56) (base : 18*2^bits ≤ s.nr 58)
    (rootAbove : 18*2^bits ≤ rootBuffer.nr 17) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (frame : SchedulerPrivateArrays (3*(limit*maxBirth+1)) (s.nr 58) (s.nr 59) s t allocation),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b ∧
      ∀ j, 17 ≤ j → j ≤ 24 → (next.buffers b.start.key).nr j = (old.buffers b.start.key).nr j) :=
  ⟨@installedRootBuffer_data,
    @sourceYield_pc_le,
    @sourceYield_history,
    @sourceYield_snapshot_work_le,
    @schedulerBirthHeader_calibration,
    @samplerMemory_administrative,
    @installedSampler_context,
    @samplerInput_of_birth,
    @samplerInput_retained_at_birth⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch

open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts

private theorem scheduler_initial_replay_entry_specifications : ((∀ {buffer s t : ArithmeticState}
    (floor : t.nr 56 = s.nr 56) (metadata : t.nr 57 = s.nr 57)
    (unchanged : ∀ i,
      (metadataHead (atContext s 1) ≤ i ∧ i < metadataHead (atContext s 1)+9) ∨
        (∃ j, 17 ≤ j ∧ j ≤ 20 ∧ buffer.nr j ≤ i ∧ i < buffer.nr j+buffer.nr (j+4)) →
      t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinRootBufferFrame buffer s t) ∧
  (∀ {P : OnlineProgram} {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {ω : BucketTape} {q : InteractionState}
    (scope : ∀ i < ticks,
      ∃ op : ArithmeticInstruction,
        P[((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc]? = some (.core op) ∧
        destination (.core op) ≠ some (false,1)),
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.nr 1 = q.machine.nr 1) ∧
  (∀ {P : OnlineProgram} {base n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {ω : BucketTape} {s : InteractionState}
    (scope : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      ∃ op : ArithmeticInstruction, P[q.machine.pc]? = some (.core op) ∧ base ≤ q.machine.pc ∧
        SchedulerTargetsAtLeast (base+1) (.core op))
    (running : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).done = false)
    (live : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.halted = false),
    ∀ i, 0 < i → i ≤ ticks → base < ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc) ∧
  (∀ (base dispatch : ℕ) (regs : List (Bool × ℕ)),
    ∀ inst ∈ schedulerDecompositionCallback base dispatch regs, ∃ op : ArithmeticInstruction,
      inst = .core op ∧ destination (.core op) ≠ some (false,1)) ∧
  (∀ {P pre post : OnlineProgram} {targets : List ℕ} {n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre++(resumeDispatchCode pre.length targets).map OnlineInstruction.core++post)
    (inside : ∀ i < ticks,
      let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc
      pre.length ≤ pc ∧ pc < pre.length+(resumeDispatchCode pre.length targets).length),
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.nr 1 = s.machine.nr 1) ∧
  (∀ (P callbackPre callbackPost gatePre gatePost normalizePre normalizePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (replay childPC bits floor slots n m T : ℕ)
    (ε : ℝ) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (edits : List PieceEdit) (final : List ExpanderPiece)
    (callback : P = callbackPre++schedulerDecompositionCallback callbackPre.length gatePre.length regs++callbackPost)
    (gate : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalizePre.length replay)]++gatePost)
    (normalizer : P = normalizePre++(schedulerInitialReportCode normalizePre.length replay).map .core++normalizePost)
    (pc : s.machine.pc = callbackPre.length) (live : s.machine.halted = false) (running : s.done = false)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (metadata : metadataHead s.machine+9 ≤ floor)
    (metadataPositive : 0 < metadataHead s.machine)
    (empty : SchedulerEmptyLedger s.machine)
    (rowsAt : readOutput (activeChildState s.machine childPC) = rows)
    (decoded : decodeEdits rows.length rows = some edits)
    (valid : applyPieceEdits [] edits = some final) (space : rows.length+4 ≤ 2^bits)
    (firstTag : s.machine.nr 63 = 0),
    let step := bernsteinRoutedStep slots P n m T ε G S
    ∃ callbackTicks normalizeTicks,
      callbackTicks = regs.length*(4*bits+11)+24+(2*(4*bits+6)+8)+3 ∧
      normalizeTicks ≤ 4*bits+24+7*(3*rows.length+1)+((8*bits+54)*edits.length+2)+
        7+((edits.map fun e => (8*bits+60)*pieceEditRecords e).sum+2)+7 ∧
      let origin := (step^[callbackTicks+2] (s,tapes)).1
      let t := step^[normalizeTicks+(callbackTicks+2)] (s,tapes)
      StoredChild regs (atContext origin.machine 1) (activeChildState s.machine childPC) ∧
      SchedulerInitialReplayInput replay childPC bits floor (edits.foldl advancePieceBatches []) t.1 ∧
      SchedulerSavedInitialReport origin.machine t.1.machine ∧
      t.1 = {s with machine := t.1.machine,work := s.work+(normalizeTicks+(callbackTicks+2))} ∧
      t.2 = tapes ∧ t.1.machine.nr 63 = 1 ∧
      (∀ ctx < 2^bits-2-rows.length, 2 ≤ ctx → ∀ j,
        contextBankView t.1.machine.nm floor bits ctx j = 0 ∧
        contextBankView t.1.machine.rm floor bits ctx j = 0) ∧
      (∀ i < floor, t.1.machine.nm i = origin.machine.nm i ∧ t.1.machine.rm i = origin.machine.rm i) ∧
      origin.machine.nr 56 = s.machine.nr 56 ∧ origin.machine.nr 57 = s.machine.nr 57 ∧
      (∀ j : Fin 9, origin.machine.nm (metadataHead (atContext origin.machine 1)+j.val) =
        s.machine.nr (childMetadataRegisters[j.val]'(j.isLt.trans_le (by decide : 9 ≤ childMetadataRegisters.length)))) ∧
      (∀ i < s.machine.nr 56, metadataHead (atContext origin.machine 1)+9 ≤ i →
        origin.machine.nm i = s.machine.nm i ∧ origin.machine.rm i = s.machine.rm i) ∧
      origin.machine.nm (contextAddress bits 1 (floor+childDataCell 0)) = rows.length ∧
      (∀ r ∈ ([38,41,57,58] : List ℕ), t.1.machine.nr r = s.machine.nr r) ∧
      t.1.machine.nr 61 = 2*2^bits ∧
      (∀ i < normalizeTicks, let v := (step^[i+(callbackTicks+2)] (s,tapes)).1
        normalizePre.length ≤ v.machine.pc ∧
        v.machine.pc < normalizePre.length+(schedulerInitialReportCode normalizePre.length replay).length) ∧
      t.1.machine.rm (t.1.machine.nr 57) = s.machine.rm (s.machine.nr 57) ∧
      (∀ forbidden,
        (forbidden < callbackPre.length ∨
          callbackPre.length+(schedulerDecompositionCallback callbackPre.length gatePre.length regs).length ≤ forbidden) →
        (forbidden < gatePre.length ∨ gatePre.length+2 ≤ forbidden) →
        ∀ i < callbackTicks+2, let v := (step^[i] (s,tapes)).1
        v.machine.pc ≠ forbidden ∧ v ∉ schedulerDrawStates P ∧ v.machine.nr 1 = s.machine.nr 1 ∧
        (callbackPre.length < gatePre.length → callbackPre.length < normalizePre.length →
          callbackPre.length < replay → 0 < i → callbackPre.length < v.machine.pc)) ∧
      t.1.machine.rr 62 = s.machine.rr 62) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {entry childPC bits floor slots limit strength maxBirth rawRows : ℕ}
    {η : ℝ} {B : ResourceBounds} {regs : List (Bool × ℕ)} {pieces : List PieceBatch}
    {s : InteractionState} {origin : ArithmeticState} {tapes : Fin (slots+1) → BucketTape}
    (ready : SchedulerInitialReplayInput entry childPC bits floor pieces s)
    (saved : SchedulerSavedInitialReport origin s.machine)
    (space : 2 ≤ limit) (reserved : limit ≤ 2^bits-2-rawRows)
    (empty : ∀ ctx < 2^bits-2-rawRows, 2 ≤ ctx → ∀ i,
      contextBankView s.machine.nm floor bits ctx i = 0 ∧ contextBankView s.machine.rm floor bits ctx i = 0),
    let rows := readOutput (activeChildState s.machine childPC)
    let edits := initialSamplerEdits pieces
    ∃ scan : SchedulerPassInvariant regs entry childPC bits 1 floor rows
        ⟨frameRecordCount edits,fun _ => 0,[]⟩ edits s,
      BernsteinReplayMemory true limit origin s.machine ∧
      BernsteinSamplerArchive strength maxBirth slots B η scan.pieces tapes authority) ∧
  (∀ (pieces : List PieceBatch)
    (unique : (pieces.map fun b => b.start.key).Nodup),
    applyPieceEdits [] (initialSamplerEdits pieces) =
      some (((initialSamplerEdits pieces).foldl advancePieceBatches []).map PieceBatch.checkpoint)) ∧
  (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    frameRecordCount (initialSamplerEdits (edits.foldl advancePieceBatches batches)) ≤
      frameRecordCount (initialSamplerEdits batches)+frameRecordCount edits) ∧
  (∀ {regs : List (Bool × ℕ)}
    {entry childPC bits floor limit maxBirth strength slots : ℕ} {rows : Graph} {scan : FrameScanState}
    {edits : List PieceEdit} {q : InteractionState} {first : Bool} {origin : ArithmeticState}
    {B : ResourceBounds} {η : ℝ} {unread : Fin (slots+1) → BucketTape}
    (ready : SchedulerPassInvariant regs entry childPC bits 1 floor rows scan edits q)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread)
    (memory : BernsteinReplayMemory first limit origin q.machine)
    (offset : floor = 32*2^bits) (metadata : q.machine.nr 57 = 8*2^bits)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits),
    3*q.machine.nm 0 < floor ∧
    (∀ j < 2^bits, 3*q.machine.nm 0 < q.machine.nr 57+9*j ∧ q.machine.nr 57+9*j+9 ≤ floor) ∧
    (∀ b ∈ scan.batches, metadataHead (atContext q.machine (ready.pieces.slot b.start.key))+9 ≤ floor)) ∧
  (∀ {base seen later : ℕ} {s t : ArithmeticState}
    (frame : SchedulerAdministrativeFrame s t) (bound : s.nr 58 ≤ base+4*seen) (consumed : seen ≤ later),
    t.nr 58 ≤ base+4*later) ∧
  (∀ {base seen lower upper slot key : ℕ} {parents : List ℕ} {edges : Graph} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper slot s t (childInputCells parents.length edges.length))
    (bound : s.nr 58 ≤ base+4*seen),
    t.nr 58 ≤ base+4*(seen+pieceEditRecords (.create key parents edges))) ∧
  (∀ {base seen lower upper slot key id : ℕ} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper slot s t)
    (bound : s.nr 58 ≤ base+4*seen),
    t.nr 58 ≤ base+4*(seen+pieceEditRecords (.eraseEdge key id))) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ) (regs : List (Bool × ℕ))
    (ε η : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (edits : List PieceEdit) (batches : List PieceBatch) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (first : Bool) (origin : ArithmeticState)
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
    (rootFits : 1 < 2^bits) (decoded : decodeEdits rows.length rows = some edits)
    (valid : applyPieceEdits (batches.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (memory : BernsteinReplayMemory first limit origin s.machine)
    (allocationBudget : s.machine.nr 59+edits.countP PieceEdit.creates ≤ limit)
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
    (Account : ∀ (records work : ℕ) {pieces : List PieceBatch} {q : ArithmeticState},
      SchedulerLiveLedger regs pieces q → Prop)
    (accountInitially : Account 0 0 ready.pieces)
    (accountAdmin : ∀ records work available {before after : List PieceBatch} {q r : ArithmeticState}
      (old : SchedulerLiveLedger regs before q) (next : SchedulerLiveLedger regs after r),
      records ≤ available → SchedulerAdministrativeFrame q r →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      Account records work old → Account available work next)
    (arenaFloor : floor = 32*2^bits) (packedBound : 3*(limit*maxBirth+1) < 8*2^bits)
    (arenaRegisters : ∀ q unread, Keep q unread → q.machine.nr 57 = 8*2^bits ∧ q.machine.nr 41 = 8*2^bits)
    (activate : ∀ scan edit rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q),
      edit ∈ edits →
      BernsteinReplayEdits scan (edit::rest) (edits.foldl advancePieceBatches batches) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory first limit origin q.machine →
      Keep q unread →
      Observe q state.pieces unread →
      q.machine.nr 59+(edit::rest).countP PieceEdit.creates ≤ limit →
      (match edit with | .remove _ => False | .create key _ _ | .eraseEdge key _ => .remove key ∉ rest) →
      ∀ records spent, records+pieceEditRecords edit ≤ frameRecordCount edits → Account records spent state.pieces →
      ∃ ticks, let advanced := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
        ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan edit) rest advanced.1,
          BernsteinSamplerArchive strength maxBirth slots B η next.pieces advanced.2 authority ∧
          BernsteinReplayMemory first limit origin advanced.1.machine ∧
          advanced.1.outputs = q.outputs ∧ advanced.1.G = q.G ∧ advanced.1.work = q.work+ticks ∧
          advanced.1.machine.nr 59 = q.machine.nr 59+(if edit.creates then 1 else 0) ∧
          (first = true → ticks ≤ activationRate*pieceEditRecords edit) ∧ Keep advanced.1 advanced.2 ∧
          Account (records+pieceEditRecords edit) (spent+ticks) next.pieces ∧
          Observe advanced.1 next.pieces advanced.2),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ finished : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          ⟨0,fun _ => 0,edits.foldl advancePieceBatches batches⟩ [] t.1,
        BernsteinSamplerArchive strength maxBirth slots B η finished.pieces t.2 authority ∧
        BernsteinReplayMemory first limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧
        ∃ administrative active, t.1.work = s.work+administrative+active ∧
          administrative ≤ (28*bits+158)*edits.length+(8*bits+75)*ready.pieces.retirementRows edits+(8*bits+25) ∧
          (first = true → active ≤ activationRate*frameRecordCount edits) ∧
          Account (frameRecordCount edits) active finished.pieces ∧ Observe t.1 finished.pieces t.2) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P callbackPre callbackPost gatePre gatePost normalizePre normalizePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (prepass childPC bits floor slots limit n m T strength maxBirth : ℕ)
    (ε C φ η : ℝ) (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (frame : Snapshot) (later : List Snapshot)
    (callback : P = callbackPre++schedulerDecompositionCallback callbackPre.length gatePre.length regs++callbackPost)
    (gate : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalizePre.length prepass)]++gatePost)
    (normalizer : P = normalizePre++(schedulerInitialReportCode normalizePre.length prepass).map .core++normalizePost)
    (pc : s.machine.pc = callbackPre.length) (live : s.machine.halted = false) (running : s.done = false)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (metadata : metadataHead s.machine+9 ≤ floor) (metadataPositive : 0 < metadataHead s.machine)
    (empty : SchedulerEmptyLedger s.machine)
    (visible : readOutput (activeChildState s.machine childPC) = frame.H)
    (source : ValidDecompositionTrace C φ n m [] (frame::later))
    (space : frame.H.length+4 ≤ 2^bits) (limitPos : 2 ≤ limit)
    (reserved : limit ≤ 2^bits-2-frame.H.length)
    (firstTag : s.machine.nr 63 = 0),
    ∃ callbackTicks normalizeTicks pieces,
      callbackTicks = regs.length*(4*bits+11)+24+(2*(4*bits+6)+8)+3 ∧
      normalizeTicks ≤ 4*bits+24+7*(3*frame.H.length+1)+((8*bits+54)*frame.H.length+2)+
        7+((8*bits+60)*frame.H.length+2)+7 ∧
      let step := bernsteinRoutedStep slots P n m T ε G S
      let origin := (step^[callbackTicks+2] (s,tapes)).1
      let t := step^[normalizeTicks+(callbackTicks+2)] (s,tapes)
      let report := readOutput (activeChildState t.1.machine childPC)
      let edits := initialSamplerEdits pieces
      let samplers := edits.foldl advancePieceBatches []
      let original := pieces.map PieceBatch.checkpoint
      ∃ ready : SchedulerPassInvariant regs prepass childPC bits 1 floor report
          ⟨frameRecordCount edits,fun _ => 0,[]⟩ edits t.1,
        StoredChild regs (atContext origin.machine 1) (activeChildState s.machine childPC) ∧
        BernsteinReplayMemory true limit origin.machine t.1.machine ∧
        BernsteinSamplerArchive strength maxBirth slots B η ready.pieces t.2 authority ∧
        decodeEdits report.length report = some edits ∧
        applyPieceEdits [] edits = some (samplers.map PieceBatch.checkpoint) ∧
        ValidDecomposition C φ n m frame.G original ∧ ValidDecompositionTrace C φ n m original later ∧
        List.Forall₂ SamplerMatchesPiece pieces samplers ∧ t.1.machine.nr 63 = 1 ∧
        t.1 = {s with machine := t.1.machine,work := s.work+(normalizeTicks+(callbackTicks+2))} ∧
        t.2 = tapes ∧ (∀ i < floor, t.1.machine.nm i = origin.machine.nm i ∧ t.1.machine.rm i = origin.machine.rm i) ∧
        origin.machine.nr 56 = s.machine.nr 56 ∧ origin.machine.nr 57 = s.machine.nr 57 ∧
        (∀ j : Fin 9, origin.machine.nm (metadataHead (atContext origin.machine 1)+j.val) =
          s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
        (∀ i < s.machine.nr 56, metadataHead (atContext origin.machine 1)+9 ≤ i →
          origin.machine.nm i = s.machine.nm i ∧ origin.machine.rm i = s.machine.rm i) ∧
        frameRecordCount edits ≤ frame.H.length ∧
        origin.machine.nm (contextAddress bits 1 (floor+childDataCell 0)) = frame.H.length ∧
        (∀ r ∈ ([38,41,57,58] : List ℕ), t.1.machine.nr r = s.machine.nr r) ∧
        t.1.machine.nr 61 = 2*2^bits ∧
        t.1.machine.nr 59 = 2 ∧
        (∀ i < normalizeTicks, let v := (step^[i+(callbackTicks+2)] (s,tapes)).1
          normalizePre.length ≤ v.machine.pc ∧
          v.machine.pc < normalizePre.length+(schedulerInitialReportCode normalizePre.length prepass).length) ∧
        t.1.machine.rm (t.1.machine.nr 57) = s.machine.rm (s.machine.nr 57) ∧
        (∀ forbidden,
          (forbidden < callbackPre.length ∨
            callbackPre.length+(schedulerDecompositionCallback callbackPre.length gatePre.length regs).length ≤ forbidden) →
          (forbidden < gatePre.length ∨ gatePre.length+2 ≤ forbidden) →
          ∀ i < callbackTicks+2, let v := (step^[i] (s,tapes)).1
          v.machine.pc ≠ forbidden ∧ v ∉ schedulerDrawStates P ∧ v.machine.nr 1 = s.machine.nr 1 ∧
          (callbackPre.length < gatePre.length → callbackPre.length < normalizePre.length →
            callbackPre.length < prepass → 0 < i → callbackPre.length < v.machine.pc)) ∧
      t.1.machine.rr 62 = s.machine.rr 62) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (C K samplingK d n m T slots limit strength maxBirth : ℕ)
    (decomposer : OnlineProgram) (ε η : ℝ) (B : ResourceBounds) (G : Graph)
    (S strategy : Strategy) (ω : BucketTape) (tapes : Fin (slots+1) → BucketTape)
    (rootSlot : 1 ≤ slots) (positive : 0 < n) (dense : n < m) (capacity : G.length ≤ m)
    (unit : UnweightedInput G) (limitPos : 2 ≤ limit)
    (configuredStrength : strength = samplingK*(capacityBits m)^2)
    (success : SuccessfulDecomposition decomposer C (schedulerConductance K m) n m T G strategy (tapes ⟨1,by omega⟩))
    (arena : ∀ rows : ℕ, (rows : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 →
      limit+rows+2 ≤ 2^((d+1)*capacityBits m)),
    bernsteinInitialized_firstReplaySpec (authority := authority) C K samplingK d n m T slots limit strength maxBirth
      decomposer ε η B G S strategy ω tapes rootSlot positive dense capacity unit limitPos configuredStrength success arena)) :=
  scheduler_dense_boundaries_specifications.1

private theorem scheduler_published_boundary_specifications : ((∀ (P pre post child : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T resume slots maxBirth : ℕ) (C φ ε A : ℝ) (B samplerBounds : ResourceBounds)
    (G : Graph) (S : Strategy) (ω : BucketTape) (tapes : Fin (slots+1) → BucketTape)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (zeroBudget : (0 : ℝ) ≤ updateBudget B m 0 ε)
    (carry : Snapshot → Snapshot → (InteractionState × (Fin (slots+1) → BucketTape)) → Prop)
    (startupRun :
      let step := bernsteinRoutedStep slots P n m T ε G S
      ∃ ticks,
        let arrived := step^[ticks] (({G := G} : InteractionState),tapes)
        let frame := publicationSnapshot arrived.1
        arrived.1.outputs = [] ∧ (frame.work : ℝ) ≤ initBudget B n m ε ∧
          Nonempty (BernsteinPublishReady pre child regs C φ ε A samplerBounds n m maxBirth arrived.1) ∧
          carry frame frame (step arrived))
    (unitUpdate :
      let step := bernsteinRoutedStep slots P n m T ε G S
      ∀ first prior state, BernsteinAfterPublication pre n m prior state.1 → carry first prior state →
        state.1.done = false → ValidGraph n state.1.G → state.1.G.length ≤ m → UnweightedInput state.1.G →
        ∀ add id u v, state.1.message = forwardedMessage add id u v 1 →
          state.1.outputs.length < T+1 ∧
          ∃ ticks,
            let arrived := step^[ticks] state
            let frame := publicationSnapshot arrived.1
            arrived.1.outputs = state.1.outputs ∧
              (frame.work : ℝ)-first.work ≤ updateBudget B m state.1.outputs.length ε ∧
              Nonempty (BernsteinPublishReady pre child regs C φ ε A samplerBounds n m maxBirth arrived.1) ∧
              carry first frame (step arrived)),
    Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes)) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy}
    {s : InteractionState} {tapes : Fin (slots+1) → BucketTape} (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      t.1 = {s with machine := t.1.machine,work := s.work+ticks} ∧ t.2 = tapes ∧ t.1.machine.nr 63 = 2 ∧
        StoredChild regs (atContext t.1.machine 1) ready.root ∧
        ticks = bernsteinReplayExitTicks s.machine ∧
        SchedulerRootRestoreFrame s.machine t.1.machine ∧
        ∃ next : BernsteinPublishReady publishPre (RAMImplementation.sampledRefreshProgram strength) regs C φ ε A B n m maxBirth t.1,
          next.pieces = ready.pieces ∧ next.samplers = ready.samplers ∧
            BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) next.ledger t.2 authority ∧
            next.ledger.slot = ready.cursor.pieces.slot ∧ next.ledger.paused = ready.cursor.pieces.paused) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {tapes : Fin (slots+1) → BucketTape} {first : Bool} {origin : ArithmeticState}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory first limit origin s.machine)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (oneFrame : root.outputs.length = s.outputs.length+1)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = s.outputs++[frame] ∧ out.1.work = s.work+(ticks+1) ∧ out.1.work = frame.work ∧ out.2 = tapes ∧
      BernsteinAfterPublication publishPre n m frame out.1 ∧ Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
      (∃ carried : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
        frame out.1 out.2 authority, carried.root = root ∧ carried.pieces = ready.pieces ∧ carried.samplers = ready.samplers ∧
          carried.rootYield.tick = rootYield.tick ∧ carried.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
          BernsteinLedgerPublicationMatch ready.cursor.pieces carried.ledger) ∧
      BernsteinReplayMemory false limit out.1.machine out.1.machine ∧ out.1.machine.nr 63 = 2 ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine) ∧
  (∀ {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate adminRate birthRate eraseRate elapsed : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {full tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {nativeFirst : Snapshot}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory true limit origin s.machine)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (rootOutput : root.outputs = [nativeFirst]) (initialGraphUnit : UnweightedInput G) (empty : s.outputs = [])
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (reach : (bernsteinRoutedStep slots P n m T ε G S)^[elapsed] (({G := G} : InteractionState),full) = (s,tapes)),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = [frame] ∧ frame.work = s.work+(ticks+1) ∧
      (∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
        rootRate adminRate birthRate eraseRate G S strategy tape full frame frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = List.replicate (out.1.machine.nr 59-2) ⟨0,0,0,0⟩) ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine) ∧
  (∀ {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate birthRate eraseRate elapsed : ℕ} {ε C φ A : ℝ} {B : ResourceBounds}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {oldState s root : InteractionState}
    {full oldUnread tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {first prior sourceFrame : Snapshot}
    (old : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first prior oldState oldUnread authority)
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory false limit origin s.machine) (tag : s.machine.nr 63 = 2)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (unitPrefix : ∀ i ≤ rootYield.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (reported : root.outputs = old.publication.root.outputs++[sourceFrame]) (publicUnchanged : s.outputs = oldState.outputs)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[elapsed] (oldState,oldUnread) = (s,tapes))
    {editCount retired nativeTicks rootTicks scanTicks childTicks : ℕ}
    (accounts : SchedulerFrameAccounts birthRate eraseRate (old.charge.accounts.map ChildWorkAccount.records).sum
      (old.charge.accounts.map ChildWorkAccount.work).sum sourceFrame.H.length childTicks (s.machine.nr 59))
    (allocated : s.machine.nr 59 ≤ oldState.machine.nr 59+sourceFrame.H.length)
    (nativeBefore : old.nativeFirst.work ≤ old.publication.root.work)
    (nativeWork : root.work = old.publication.root.work+nativeTicks)
    (preWork : oldState.work ≤ s.work)
    (preBudget : s.work ≤ oldState.work+rootTicks+scanTicks+childTicks+2)
    (bitPositive : 0 < bits) (edits : editCount ≤ sourceFrame.H.length) (retire : retired ≤ sourceFrame.H.length+1)
    (rootCharge : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25)),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = oldState.outputs++[frame] ∧
      out.1.work = frame.work ∧ out.1.work = s.work+(ticks+1) ∧ out.1.machine.nr 59 = s.machine.nr 59 ∧
      SchedulerRootRestoreFrame s.machine out.1.machine ∧
      ∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
        rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = accounts.charge.accounts) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (decomposer : OnlineProgram) (C K samplingK d slots n m T maxBirth strength : ℕ)
    (ε A : ℝ) (B samplerBounds : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (tapes : Fin (slots+1) → BucketTape)
    (nonnegative : 0 ≤ ε*(schedulerConductance K m)^5/(2*(C : ℝ)^2))
    (zeroBudget : (0 : ℝ) ≤ updateBudget B m 0 ε)
    (carry : Snapshot → Snapshot → (InteractionState × (Fin (slots+1) → BucketTape)) → Prop),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let coordinator := (entry+schedulerBodyLength decomposer)+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry decomposer child) regs
      schedulerRetireHandler schedulerReconcileHandler
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    let φ := schedulerConductance K m
    let bits := (d+1)*capacityBits m
    let floor := 32*2^bits
    let step := bernsteinRoutedStep slots P n m T ε G S
    (∃ ticks childPC, let exit := step^[ticks] (({G := G} : InteractionState),tapes)
      let atYield := step^[bernsteinReplayExitTicks exit.1.machine] exit
      Nonempty (BernsteinReplayExit loc.replay regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC
        exit.1 exit.2 authority) ∧ exit.1.outputs = [] ∧
      ((exit.1.work+bernsteinReplayExitTicks exit.1.machine+1 : ℕ) : ℝ) ≤ initBudget B n m ε ∧
      carry (publicationSnapshot atYield.1) (publicationSnapshot atYield.1) (step atYield)) →
    (∀ pre : OnlineProgram, pre.length = loc.publish → ∀ first prior state,
      BernsteinAfterPublication pre n m prior state.1 → carry first prior state →
      state.1.done = false → ValidGraph n state.1.G → state.1.G.length ≤ m → UnweightedInput state.1.G →
      ∀ add id u v, state.1.message = forwardedMessage add id u v 1 → state.1.outputs.length < T+1 ∧
        ∃ ticks childPC, let exit := step^[ticks] state
          let atYield := step^[bernsteinReplayExitTicks exit.1.machine] exit
          Nonempty (BernsteinReplayExit loc.replay regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC
            exit.1 exit.2 authority) ∧ exit.1.outputs = state.1.outputs ∧
          ((exit.1.work+bernsteinReplayExitTicks exit.1.machine+1 : ℕ) : ℝ)-first.work ≤
            updateBudget B m state.1.outputs.length ε ∧ carry first (publicationSnapshot atYield.1) (step atYield)) →
    Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes)) ∧
  (∀ (realize : Bernstein59InstalledBoundaries),
    BernsteinInitializedExecution) ∧
  (∀ (reference : BernsteinSamplerReference)
    (runtime : Bernstein59InstalledBoundaries),
    bernsteinTheorem58 → DecrementalExpanderSparsification → DenseUnweightedScheduler)) :=
  scheduler_dense_boundaries_specifications.2.2.2

private theorem BernsteinRootBufferFrame.of_arrays : (∀ {buffer s t : ArithmeticState}
    (floor : t.nr 56 = s.nr 56) (metadata : t.nr 57 = s.nr 57)
    (unchanged : ∀ i,
      (metadataHead (atContext s 1) ≤ i ∧ i < metadataHead (atContext s 1)+9) ∨
        (∃ j, 17 ≤ j ∧ j ≤ 20 ∧ buffer.nr j ≤ i ∧ i < buffer.nr j+buffer.nr (j+4)) →
      t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinRootBufferFrame buffer s t) :=
  scheduler_initial_replay_entry_specifications.1

private theorem bernsteinReplay_geometry : (∀ {regs : List (Bool × ℕ)}
    {entry childPC bits floor limit maxBirth strength slots : ℕ} {rows : Graph} {scan : FrameScanState}
    {edits : List PieceEdit} {q : InteractionState} {first : Bool} {origin : ArithmeticState}
    {B : ResourceBounds} {η : ℝ} {unread : Fin (slots+1) → BucketTape}
    (ready : SchedulerPassInvariant regs entry childPC bits 1 floor rows scan edits q)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread)
    (memory : BernsteinReplayMemory first limit origin q.machine)
    (offset : floor = 32*2^bits) (metadata : q.machine.nr 57 = 8*2^bits)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits),
    3*q.machine.nm 0 < floor ∧
    (∀ j < 2^bits, 3*q.machine.nm 0 < q.machine.nr 57+9*j ∧ q.machine.nr 57+9*j+9 ≤ floor) ∧
    (∀ b ∈ scan.batches, metadataHead (atContext q.machine (ready.pieces.slot b.start.key))+9 ≤ floor)) :=
  scheduler_initial_replay_entry_specifications.2.2.2.2.2.2.2.2.2.1

private theorem bernsteinReplay_cursor_admin : (∀ {base seen later : ℕ} {s t : ArithmeticState}
    (frame : SchedulerAdministrativeFrame s t) (bound : s.nr 58 ≤ base+4*seen) (consumed : seen ≤ later),
    t.nr 58 ≤ base+4*later) :=
  scheduler_initial_replay_entry_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem bernsteinReplay_cursor_birth : (∀ {base seen lower upper slot key : ℕ} {parents : List ℕ} {edges : Graph} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper slot s t (childInputCells parents.length edges.length))
    (bound : s.nr 58 ≤ base+4*seen),
    t.nr 58 ≤ base+4*(seen+pieceEditRecords (.create key parents edges))) :=
  scheduler_initial_replay_entry_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem bernsteinReplay_cursor_erase : (∀ {base seen lower upper slot key id : ℕ} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper slot s t)
    (bound : s.nr 58 ≤ base+4*seen),
    t.nr 58 ≤ base+4*(seen+pieceEditRecords (.eraseEdge key id))) :=
  scheduler_initial_replay_entry_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem bernsteinExecuteFrame_certified : (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ) (regs : List (Bool × ℕ))
    (ε η : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (edits : List PieceEdit) (batches : List PieceBatch) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (first : Bool) (origin : ArithmeticState)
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
    (rootFits : 1 < 2^bits) (decoded : decodeEdits rows.length rows = some edits)
    (valid : applyPieceEdits (batches.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (memory : BernsteinReplayMemory first limit origin s.machine)
    (allocationBudget : s.machine.nr 59+edits.countP PieceEdit.creates ≤ limit)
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
    (Account : ∀ (records work : ℕ) {pieces : List PieceBatch} {q : ArithmeticState},
      SchedulerLiveLedger regs pieces q → Prop)
    (accountInitially : Account 0 0 ready.pieces)
    (accountAdmin : ∀ records work available {before after : List PieceBatch} {q r : ArithmeticState}
      (old : SchedulerLiveLedger regs before q) (next : SchedulerLiveLedger regs after r),
      records ≤ available → SchedulerAdministrativeFrame q r →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      Account records work old → Account available work next)
    (arenaFloor : floor = 32*2^bits) (packedBound : 3*(limit*maxBirth+1) < 8*2^bits)
    (arenaRegisters : ∀ q unread, Keep q unread → q.machine.nr 57 = 8*2^bits ∧ q.machine.nr 41 = 8*2^bits)
    (activate : ∀ scan edit rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q),
      edit ∈ edits →
      BernsteinReplayEdits scan (edit::rest) (edits.foldl advancePieceBatches batches) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory first limit origin q.machine →
      Keep q unread →
      Observe q state.pieces unread →
      q.machine.nr 59+(edit::rest).countP PieceEdit.creates ≤ limit →
      (match edit with | .remove _ => False | .create key _ _ | .eraseEdge key _ => .remove key ∉ rest) →
      ∀ records spent, records+pieceEditRecords edit ≤ frameRecordCount edits → Account records spent state.pieces →
      ∃ ticks, let advanced := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
        ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan edit) rest advanced.1,
          BernsteinSamplerArchive strength maxBirth slots B η next.pieces advanced.2 authority ∧
          BernsteinReplayMemory first limit origin advanced.1.machine ∧
          advanced.1.outputs = q.outputs ∧ advanced.1.G = q.G ∧ advanced.1.work = q.work+ticks ∧
          advanced.1.machine.nr 59 = q.machine.nr 59+(if edit.creates then 1 else 0) ∧
          (first = true → ticks ≤ activationRate*pieceEditRecords edit) ∧ Keep advanced.1 advanced.2 ∧
          Account (records+pieceEditRecords edit) (spent+ticks) next.pieces ∧
          Observe advanced.1 next.pieces advanced.2),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ finished : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          ⟨0,fun _ => 0,edits.foldl advancePieceBatches batches⟩ [] t.1,
        BernsteinSamplerArchive strength maxBirth slots B η finished.pieces t.2 authority ∧
        BernsteinReplayMemory first limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧
        ∃ administrative active, t.1.work = s.work+administrative+active ∧
          administrative ≤ (28*bits+158)*edits.length+(8*bits+75)*ready.pieces.retirementRows edits+(8*bits+25) ∧
          (first = true → active ≤ activationRate*frameRecordCount edits) ∧
          Account (frameRecordCount edits) active finished.pieces ∧ Observe t.1 finished.pieces t.2) :=
  scheduler_initial_replay_entry_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem BernsteinReplayExit.publish_initial : (∀ {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate adminRate birthRate eraseRate elapsed : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {full tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {nativeFirst : Snapshot}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory true limit origin s.machine)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (rootOutput : root.outputs = [nativeFirst]) (initialGraphUnit : UnweightedInput G) (empty : s.outputs = [])
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (reach : (bernsteinRoutedStep slots P n m T ε G S)^[elapsed] (({G := G} : InteractionState),full) = (s,tapes)),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = [frame] ∧ frame.work = s.work+(ticks+1) ∧
      (∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
        rootRate adminRate birthRate eraseRate G S strategy tape full frame frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = List.replicate (out.1.machine.nr 59-2) ⟨0,0,0,0⟩) ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine) :=
  scheduler_published_boundary_specifications.2.2.2.1

private theorem scheduler_replay_reach_specifications : ((∀ {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {time ticks : ℕ}
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (phase : ∀ i < ticks,
      let step := bernsteinRoutedStep slots P n m T ε G S
      let q := (step^[i] (step^[time] (({G := G} : InteractionState),full))).1
      q ∉ schedulerLiveEntry slots entry slot ∧ (q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot)),
    BernsteinUnusedSlot P slots entry n m T ε G S full slot (ticks+time)) ∧
  (∀ {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {time ticks : ℕ}
    {s : InteractionState} (ω : BucketTape)
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (position : (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full) = (s,unread))
    (noDraw : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (coordinator : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc ≠ entry),
    BernsteinUnusedSlot P slots entry n m T ε G S full slot (ticks+time)) ∧
  (∀ (pre post : OnlineProgram) (code : List ArithmeticInstruction)
    (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate pre.length .halt++code))^[ticks] s.machine).halted = false),
    let P := pre++code.map .core++post
    let step := bernsteinRoutedStep slots P n m T ε G S
    (step^[ticks] (s,unread)).2 = unread ∧
      (∀ i < ticks, let q := (step^[i] (s,unread)).1
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length)) ∧
  (∀ {P pre post : OnlineProgram} {code : List ArithmeticInstruction}
    {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {s : InteractionState}
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (position : (bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread))
    (layout : P = pre++code.map .core++post)
    (window : ∀ i < ticks, let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length)
    (outside : entry < pre.length ∨ pre.length+code.length ≤ entry),
    BernsteinUnusedSlot P slots entry n m T ε G S full slot (ticks+time)) ∧
  (∀ {pre post : OnlineProgram} {code : List ArithmeticInstruction}
    {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {s : InteractionState}
    (ω : BucketTape)
    (prior : BernsteinUnusedSlot (pre++code.map .core++post) slots entry n m T ε G S full slot time)
    (position : (bernsteinRoutedStep slots (pre++code.map .core++post) n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread))
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate pre.length .halt++code))^[ticks] s.machine).halted = false)
    (outside : entry < pre.length ∨ pre.length+code.length ≤ entry),
    BernsteinUnusedSlot (pre++code.map .core++post) slots entry n m T ε G S full slot (ticks+time)) ∧
  (∀ {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {time : ℕ}
    (before : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
      q.machine.pc = entry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 < slot.val),
    BernsteinUnusedSlot P slots entry n m T ε G S full slot time) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)}
    (unused : BernsteinUnusedSlot P slots entry n m T ε G S full slot time),
    ((bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full)).2 slot = full slot) ∧
  (∀ {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape},
    BernsteinReplayReach P slots entry n m T ε G S full 0 {G := G} full) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let next := step^[ticks] (s,unread)
    s.machine.nr 59 ≤ next.1.machine.nr 59 →
    (∀ i < ticks, let q := (step^[i] (s,unread)).1
      q.machine.pc = entry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 < next.1.machine.nr 59) →
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) next.1 next.2) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {slot : Fin (slots+1)}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (fresh : s.machine.nr 59 ≤ slot.val),
    unread slot = full slot) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let next := step^[ticks] (s,unread)
    s.machine.nr 59 ≤ next.1.machine.nr 59 →
    (∀ i < ticks, let q := (step^[i] (s,unread)).1
      q.machine.pc ≠ entry ∧ ∃ instruction : ArithmeticInstruction,
        P[q.machine.pc]? = some (.core instruction)) →
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) next.1 next.2) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (history : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (allocation : s.machine.nr 59 ≤ ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.nr 59)
    (visits : ∀ i < ticks, let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      q.machine.pc = entry →
        q.machine.nr 1 < ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.nr 59),
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time)
      ((onlineStep P n m 0 T ε G false S ω)^[ticks] s) unread) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {ω : BucketTape}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread),
    let run := onlineStep P n m 0 T ε G false S ω
    let next := run^[ticks] s
    next.history.2.2 = s.history.2.2 → s.machine.nr 59 ≤ next.machine.nr 59 →
    (∀ i < ticks, ((run^[i] s).machine.pc) ≠ entry) →
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) next unread) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {forbidden : List ℕ}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden)
    («protected» : entry ∈ forbidden)
    (allocation : s.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) t.1 t.2)) :=
  scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem scheduler_source_checkpoint_specifications : ((∀ {before after : ArithmeticState} {j : ℕ}
    (registers : ∀ k, 17 ≤ k → k ≤ 22 → after.nr k = before.nr k)
    (lower : 17 ≤ j) (upper : j ≤ 20),
    bernsteinRootInputEnd after j = bernsteinRootInputEnd before j) ∧
  (∀ {buffer : ArithmeticState} {before after : ℕ}
    (reservation : BernsteinRootReservation buffer before) (cursor : before ≤ after),
    BernsteinRootReservation buffer after) ∧
  (∀ {buffer : ArithmeticState} {cursor j : ℕ}
    (reservation : BernsteinRootReservation buffer cursor)
    (lower : 17 ≤ j) (upper : j ≤ 20),
    buffer.nr j+buffer.nr (j+4) ≤ bernsteinRootInputEnd buffer j) ∧
  (∀ {decomposer : OnlineProgram} {leftEntry rightEntry n m : ℕ}
    {regs : List (Bool × ℕ)} {φ : ℝ} {G : Graph} {machine leftRoot rightRoot : ArithmeticState}
    (left : BernsteinRootBuffers decomposer leftEntry regs n m φ G machine leftRoot)
    (right : BernsteinRootBuffers decomposer rightEntry regs n m φ G machine rightRoot)
    (j : ℕ) (lo : 17 ≤ j) (hi : j ≤ 22),
    left.buffer.nr j = right.buffer.nr j) ∧
  (∀ {P : OnlineProgram} {C φ : ℝ} {n m T : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {tick : ℕ} {frame : Snapshot}
    (success : SuccessfulDecomposition P C φ n m T G strategy tape)
    (running : (interaction P n m 0 T φ G false strategy tape tick).done = false)
    (live : (interaction P n m 0 T φ G false strategy tape tick).machine.halted = false)
    (yield : let before := interaction P n m 0 T φ G false strategy tape tick
      P[before.machine.pc]? = some .yield)
    (reported : let before := interaction P n m 0 T φ G false strategy tape tick
      (pausedYield P n m 0 T φ G false tape before).outputs = [frame]),
    ∃ finish later, (interaction P n m 0 T φ G false strategy tape finish).outputs = frame::later ∧
      ValidDecompositionTrace C φ n m [] (frame::later) ∧
      (frame.work : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
      (frame.H.length : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
      ((interaction P n m 0 T φ G false strategy tape finish).done = true ∨
        ¬ UnweightedInput (interaction P n m 0 T φ G false strategy tape finish).G)) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {parked : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape parked)
    (message : EncodedUpdate) (reply : strategy parked.history = message),
    resumeYield n m 0 T false parked message = interaction P n m 0 T φ G false strategy tape (source.tick+1)) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root parent : InteractionState} {prior : Snapshot}
    (source : BernsteinSourceYield P n m T φ G strategy tape root)
    (delivery : deliver n m 0 false prior.G parent.message = some parent.G)
    (graph : root.G = prior.G) (count : root.outputs.length = parent.outputs.length)
    (room : parent.outputs.length < T+1),
    let ch := resumeYield n m 0 T false root parent.message
    ch.done = false ∧ ch.G = parent.G ∧ ch.message = parent.message) ∧
  (∀ {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m : ℕ}
    {φ : ℝ} {G : Graph} {s q : ArithmeticState} {root : ArithmeticState}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G s root)
    (move : q = {s with pc := q.pc}),
    ∃ next : BernsteinRootBuffers decomposer entry regs n m φ G q root, next.buffer = saved.buffer ∧ next.oldMessage = saved.oldMessage) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {parked : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape parked)
    (message : EncodedUpdate) (reply : strategy parked.history = message) (ticks : ℕ)
    (running : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      v.done = false)
    (live : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      v.machine.halted = false)
    (atYield : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      P[v.machine.pc]? = some .yield),
    let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
    ∃ next : BernsteinSourceYield P n m T φ G strategy tape (pausedYield P n m 0 T φ G false tape v),
      next.tick = ticks+(source.tick+1)) ∧
  (∀ {P : OnlineProgram} {φ : ℝ} {n m T finish : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    (ended : (interaction P n m 0 T φ G false strategy tape finish).done = true ∨
      ¬ UnweightedInput (interaction P n m 0 T φ G false strategy tape finish).G) (start : ℕ)
    (running : (interaction P n m 0 T φ G false strategy tape start).done = false)
    (unitPrefix : ∀ k ≤ start, UnweightedInput (interaction P n m 0 T φ G false strategy tape k).G),
    let ch := interaction P n m 0 T φ G false strategy tape start
    ∃ frame later, (interaction P n m 0 T φ G false strategy tape finish).outputs = ch.outputs++frame::later) ∧
  (∀ {P : OnlineProgram} {C φ : ℝ} {n m T : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    (success : SuccessfulDecomposition P C φ n m T G strategy tape) (start : ℕ)
    (running : (interaction P n m 0 T φ G false strategy tape start).done = false)
    (unitPrefix : ∀ k ≤ start, UnweightedInput (interaction P n m 0 T φ G false strategy tape k).G),
    let ch := interaction P n m 0 T φ G false strategy tape start
    ∃ finish frame later, (interaction P n m 0 T φ G false strategy tape finish).outputs =
      ch.outputs++frame::later ∧ ValidDecompositionTrace C φ n m []
        (interaction P n m 0 T φ G false strategy tape finish).outputs) ∧
  (∀ {decomposer : OnlineProgram} {n m T : ℕ} {C φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root : InteractionState} {pieces : List PieceBatch}
    (prior : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root pieces)
    (source : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (unitPrefix : ∀ i ≤ source.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (message : EncodedUpdate) (reply : strategy root.history = message)
    (running : (resumeYield n m 0 T false root message).done = false)
    (accepted : UnweightedInput (resumeYield n m 0 T false root message).G),
    ∃ frame later, prior.remaining = frame::later ∧
      (interaction decomposer n m 0 T φ G false strategy tape prior.finish).outputs =
        (interaction decomposer n m 0 T φ G false strategy tape (source.tick+1)).outputs++frame::later ∧
      ValidDecompositionTrace C φ n m (pieces.map PieceBatch.checkpoint) (frame::later)) ∧
  (∀ {decomposer : OnlineProgram} {n m T : ℕ} {C φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root next : InteractionState} {pieces nextPieces : List PieceBatch} {expected observed : Snapshot} {later : List Snapshot}
    (prior : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root pieces)
    (cursor : BernsteinSourceYield decomposer n m T φ G strategy tape next)
    (unitPrefix : ∀ i ≤ cursor.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (hasFrame : prior.remaining = expected::later) (published : next.outputs = root.outputs++[observed])
    (certified : ValidDecompositionTrace C φ n m (nextPieces.map PieceBatch.checkpoint) later),
    ∃ cursor : BernsteinSourceContinuation decomposer n m T C φ G strategy tape next nextPieces,
      cursor.finish = prior.finish ∧ cursor.remaining = later)) :=
  scheduler_checkpoint_specifications.1

private theorem scheduler_sampler_archive_specifications : ((∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    {ledger : SchedulerLiveLedger regs batches s} {unread : Fin (slots+1) → BucketTape}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archived : BernsteinSamplerArchive strength maxBirth slots B η ledger unread authority),
    BernsteinSamplerArchive strength maxBirth slots B η ledger unread) ∧
  (∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches following : List PieceBatch} {s t : ArithmeticState}
    {before : SchedulerLiveLedger regs batches s} {after : SchedulerLiveLedger regs following t}
    {unread future : Fin (slots+1) → BucketTape} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η before unread authority)
    (batch : PieceBatch) (member : batch ∈ batches)
    (slotAt : after.slot batch.start.key = before.slot batch.start.key)
    (pausedAt : after.paused batch.start.key = before.paused batch.start.key)
    (tape : ∀ fit : before.slot batch.start.key < slots+1,
      future ⟨after.slot batch.start.key,by rwa [slotAt]⟩ = unread ⟨before.slot batch.start.key,fit⟩),
    ∃ fit : after.slot batch.start.key < slots+1,
      ∃ actual : BernsteinLiveSampler strength maxBirth B η batch (after.paused batch.start.key),
        let shifted := future ⟨after.slot batch.start.key,fit⟩ =
          (fun i => actual.tape ((after.paused batch.start.key).history.2.2.length+i))
        match authority with
        | none => shifted
        | some valid => shifted ∧ valid (after.slot batch.start.key) actual.strategy actual.tape) ∧
  (∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches following : List PieceBatch} {s t : ArithmeticState}
    {before : SchedulerLiveLedger regs batches s} {after : SchedulerLiveLedger regs following t}
    {unread future : Fin (slots+1) → BucketTape} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η before unread authority)
    (included : ∀ b ∈ following, b ∈ batches)
    (slot : ∀ b ∈ following, after.slot b.start.key = before.slot b.start.key)
    (paused : ∀ b ∈ following, after.paused b.start.key = before.paused b.start.key)
    (tape : future = unread),
    BernsteinSamplerArchive strength maxBirth slots B η after future authority) ∧
  (∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s : ArithmeticState}
    {ledger : SchedulerLiveLedger regs batches s} {streams : Fin (slots+1) → BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ledger streams),
    ∀ b ∈ batches, (readOutput (ledger.paused b.start.key).machine).length ≤ maxBirth) ∧
  (∀ {strength maxBirth slots key : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs batches s}
    {next : SchedulerLiveLedger regs (advancePieceBatches batches (.remove key)) t}
    {unread : Fin (slots+1) → BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread)
    (slotsKept : ∀ other, other ≠ key → next.slot other = old.slot other)
    (paused : next.paused = old.paused),
    BernsteinSamplerArchive strength maxBirth slots B η next unread) ∧
  (∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    {unread : Fin (slots+1) → BucketTape} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread authority)
    (batches : after = before) (slotsKept : next.slot = old.slot) (paused : next.paused = old.paused),
    BernsteinSamplerArchive strength maxBirth slots B η next unread authority) ∧
  (∀ {strength maxBirth slots key : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {parents : List ℕ} {edges : Graph} {batches : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs batches s}
    {next : SchedulerLiveLedger regs (advancePieceBatches batches (.create key parents edges)) t}
    {unread following : Fin (slots+1) → BucketTape} {strategy : Strategy} {tape : BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread)
    (freshKey : ∀ b ∈ batches, b.start.key ≠ key)
    (used : s.nr 59 < slots+1) (slot : next.slot key = s.nr 59)
    (others : ∀ other, other ≠ key → next.slot other = old.slot other ∧ next.paused other = old.paused other)
    (shifted : following = Function.update unread ⟨s.nr 59,used⟩
      (fun i => tape ((next.paused key).history.2.2.length+i)))
    (checkpoint : Nonempty (SchedulerSamplerCheckpoint strength η (initialPieceBatch (newPiece key parents edges))
      strategy tape (next.paused key)))
    (capacity : edges.length ≤ maxBirth)
    (validBirth : ValidGraph parents.length edges) (unitBirth : UnweightedInput edges)
    (unitTape : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1)
    (ordinal : (next.paused key).outputs.length = 1)
    (success : Successful (RAMImplementation.sampledRefreshProgram strength) B parents.length edges.length 0 edges.length η edges true strategy
      (fun live H => opNorm (laplacian parents.length H-laplacian parents.length live) ≤
        η*initialMaxDegree parents.length edges) tape),
    BernsteinSamplerArchive strength maxBirth slots B η next following) ∧
  (∀ {strength maxBirth slots id : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s t : ArithmeticState} {b : PieceBatch}
    {old : SchedulerLiveLedger regs batches s}
    {next : SchedulerLiveLedger regs (advancePieceBatches batches (.eraseEdge b.start.key id)) t}
    {unread following : Fin (slots+1) → BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread) (member : b ∈ batches)
    (actual : BernsteinLiveSampler strength maxBirth B η b (old.paused b.start.key))
    (fit : old.slot b.start.key < slots+1) (slotsKept : next.slot = old.slot)
    (others : ∀ other, other ≠ b.start.key → next.paused other = old.paused other)
    (shifted : following = Function.update unread ⟨old.slot b.start.key,fit⟩
      (fun i => actual.tape ((next.paused b.start.key).history.2.2.length+i)))
    (checkpoint : Nonempty (SchedulerSamplerCheckpoint strength η {b with erasedRev := id::b.erasedRev}
      actual.strategy actual.tape (next.paused b.start.key)))
    (published : (next.paused b.start.key).outputs.length = (old.paused b.start.key).outputs.length+1)
    (removed : ({b with erasedRev := id::b.erasedRev} : PieceBatch).checkpoint.live.length+1 =
      b.checkpoint.live.length),
    BernsteinSamplerArchive strength maxBirth slots B η next following)) :=
  scheduler_checkpoint_specifications.2.1

private theorem BernsteinSamplerArchive.forget_authority : (∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    {ledger : SchedulerLiveLedger regs batches s} {unread : Fin (slots+1) → BucketTape}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archived : BernsteinSamplerArchive strength maxBirth slots B η ledger unread authority),
    BernsteinSamplerArchive strength maxBirth slots B η ledger unread) :=
  scheduler_sampler_archive_specifications.1

private theorem BernsteinReplayReach.advance_of_allocated_visits : (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (history : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (allocation : s.machine.nr 59 ≤ ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.nr 59)
    (visits : ∀ i < ticks, let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      q.machine.pc = entry →
        q.machine.nr 1 < ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.nr 59),
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time)
      ((onlineStep P n m 0 T ε G false S ω)^[ticks] s) unread) :=
  scheduler_replay_reach_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem BernsteinRootReservation.mono : (∀ {buffer : ArithmeticState} {before after : ℕ}
    (reservation : BernsteinRootReservation buffer before) (cursor : before ≤ after),
    BernsteinRootReservation buffer after) :=
  scheduler_source_checkpoint_specifications.2.1

private theorem scheduler_installed_control_specifications : ((∀ {before after : ArithmeticState} {j : ℕ}
    (registers : ∀ k, 17 ≤ k → k ≤ 22 → after.nr k = before.nr k)
    (lower : 17 ≤ j) (upper : j ≤ 20),
    bernsteinRootInputEnd after j = bernsteinRootInputEnd before j) ∧
  (∀ {buffer : ArithmeticState} {before after : ℕ}
    (reservation : BernsteinRootReservation buffer before) (cursor : before ≤ after),
    BernsteinRootReservation buffer after) ∧
  (∀ {buffer : ArithmeticState} {cursor j : ℕ}
    (reservation : BernsteinRootReservation buffer cursor)
    (lower : 17 ≤ j) (upper : j ≤ 20),
    buffer.nr j+buffer.nr (j+4) ≤ bernsteinRootInputEnd buffer j) ∧
  (∀ {decomposer : OnlineProgram} {leftEntry rightEntry n m : ℕ}
    {regs : List (Bool × ℕ)} {φ : ℝ} {G : Graph} {machine leftRoot rightRoot : ArithmeticState}
    (left : BernsteinRootBuffers decomposer leftEntry regs n m φ G machine leftRoot)
    (right : BernsteinRootBuffers decomposer rightEntry regs n m φ G machine rightRoot)
    (j : ℕ) (lo : 17 ≤ j) (hi : j ≤ 22),
    left.buffer.nr j = right.buffer.nr j) ∧
  (∀ (lead tail child : OnlineProgram) (callback slots n m T ticks : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (window : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[i] (s,tapes)).1
      lead.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry lead.length child child.length),
    ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[ticks] (s,tapes)).1.machine.rr 62 =
      s.machine.rr 62) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T ticks : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ ((schedulerParkCode pre.length regs ++
      schedulerReconcileCode (pre.length+14*regs.length+24) dispatch).map .core) ++ post)
    (window : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+
        ((schedulerParkCode pre.length regs ++ schedulerReconcileCode (pre.length+14*regs.length+24) dispatch).map
          OnlineInstruction.core).length),
    ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.rr 62 = s.machine.rr 62) ∧
  (∀ {regs : List (Bool × ℕ)} {bank : Bool} {j : ℕ},
    (bank,childReg j) ∈ schedulerPhysicalRegisters regs ↔ (bank,j) ∈ regs) ∧
  (∀ (lead tail child : OnlineProgram) (callback : ℕ) (regs : List (Bool × ℕ))
    (leading : ∀ op ∈ lead, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (following : ∀ op ∈ tail, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (native : ∀ op ∈ child, ∀ r, destination op = some r → r ∈ regs),
    ∀ op ∈ compiledSchedulerChild lead callback child tail,
      ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs) ∧
  (∀ (front decomposer child coordinator : OnlineProgram)
    (onRoot onChild : ℕ) (regs : List (Bool × ℕ))
    (leading : ∀ op ∈ front, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (following : ∀ op ∈ coordinator, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (root : ∀ op ∈ decomposer, ∀ r, destination op = some r → r ∈ regs)
    (piece : ∀ op ∈ child, ∀ r, destination op = some r → r ∈ regs),
    ∀ op ∈ schedulerProgram front decomposer child coordinator onRoot onChild,
      ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs) ∧
  (∀ (P : OnlineProgram) (regs : List (Bool × ℕ))
    (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (tracked : ∀ op ∈ P, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (time pc : ℕ),
    RegistersSupported regs (activeChildState
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine pc)) ∧
  (∀ {lead tail child : OnlineProgram} {slots callback n m T mount selected ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[i] start).1)
      mount callback lead.length (schedulerChildEntry lead.length child child.length) selected ticks)
    (mounted : ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[mount] start).1.machine.nr 1 = selected),
    ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[i] start).1.machine.nr 1 = selected) ∧
  (∀ {P code : OnlineProgram} {addr : ℕ} (block : SchedulerBlockAt P addr code),
    ∃ pre post : OnlineProgram, pre.length = addr ∧ P = pre++code++post) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let rootEntry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let childEntry := rootEntry+schedulerBodyLength decomposer
    let coordinator := childEntry+schedulerBodyLength child
    let targets := schedulerReturnTargets rootEntry decomposer child
    let loc := schedulerCoordinatorLocations coordinator targets regs schedulerRetireHandler schedulerReconcileHandler
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    ∃ pre post : OnlineProgram, pre.length = loc.birth ∧
      P = pre++schedulerBirthLaunchCode loc.birth childEntry regs++post) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let coordinator := entry+schedulerBodyLength decomposer+schedulerBodyLength child
    let targets := schedulerReturnTargets entry decomposer child
    let loc := schedulerCoordinatorLocations coordinator targets regs schedulerRetireHandler schedulerReconcileHandler
    let gate := (bernsteinSchedulerProgram C K samplingK d decomposer true).length+2
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    ∃ pre post : OnlineProgram, pre.length = loc.replay ∧
      P = pre++(schedulerFrameReplayCode loc.replay gate loc.erase loc.birth).map .core++post) ∧
  (∀ (pre post : OnlineProgram) (gate erase birth childPC bits root floor slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key : ℕ)
    (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (unread : Fin (slots+1) → BucketTape) (forbidden : List ℕ)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (running : s.done = false) (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (excluded : ∀ pc ∈ forbidden, pc < pre.length ∨
      pre.length+(schedulerFrameReplayCode pre.length gate erase birth).length ≤ pc),
    let P := pre++(schedulerFrameReplayCode pre.length gate erase birth).map .core++post
    let ticks := 4*bits+48
    let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = birth ∧ t.machine.halted = false ∧
      SchedulerBirthPayload t.machine parents edges ∧ t.machine.nr 27 = key ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧
      (∀ j, j ∈ ([38,41,59] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (gate erase birth childPC bits root floor slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key id : ℕ)
    (rest : List PieceEdit) (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (forbidden : List ℕ)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.eraseEdge key id::rest) s)
    (running : s.done = false) (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (excluded : ∀ pc ∈ forbidden, pc < pre.length ∨
      pre.length+(schedulerFrameReplayCode pre.length gate erase birth).length ≤ pc),
    let P := pre++(schedulerFrameReplayCode pre.length gate erase birth).map .core++post
    let ticks := 4*bits+38
    let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = erase ∧ t.machine.halted = false ∧
      t.machine.nr 27 = key ∧ t.machine.nr 15 = id ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      t.machine.nr 59 = s.machine.nr 59) ∧
  (∀ (pre post : OnlineProgram) (entry slots n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (unread : Fin (slots+1) → BucketTape) (parents : List ℕ) (piece : Graph)
    (forbidden : List ℕ)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (payload : SchedulerBirthPayload s.machine parents piece)
    (positive : 0 < s.machine.nr 59) (fits : s.machine.nr 59 < 2^s.machine.nr 2)
    (freshNat : contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (used : (true,2000) ∈ regs)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (excluded : ∀ address ∈ forbidden, address < pre.length ∨
      pre.length+(schedulerBirthLaunchCode pre.length entry regs).length ≤ address),
    let P := pre++schedulerBirthLaunchCode pre.length entry regs++post
    let ticks := ((regs.length+1)*(4*s.machine.nr 2+11)+4)+
      ((12*s.machine.nr 2+45)+(7*s.machine.nr 10+26*s.machine.nr 11+43))
    let mounted := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      mounted.machine.pc = entry ∧ mounted.done = false ∧ mounted.machine.halted = false ∧
      mounted.machine.nr 1 = s.machine.nr 59 ∧ mounted.machine.nr 59 = s.machine.nr 59+1 ∧
      ChildInputArrays mounted.machine parents.length piece.length (s.machine.rm (s.machine.nr 57)) piece ([],[])) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    ∀ op ∈ bernsteinInitializedSchedulerProgram C K samplingK d decomposer, ∀ r,
      destination op = some r → r ∈ schedulerPhysicalRegisters regs)) :=
  scheduler_installed_runs_specifications.1

private theorem BernsteinRootReservation.occupied_le : (∀ {buffer : ArithmeticState} {cursor j : ℕ}
    (reservation : BernsteinRootReservation buffer cursor)
    (lower : 17 ≤ j) (upper : j ≤ 20),
    buffer.nr j+buffer.nr (j+4) ≤ bernsteinRootInputEnd buffer j) :=
  scheduler_installed_control_specifications.2.2.1

private theorem scheduler_quiet_control_specifications : ((∀ {P : OnlineProgram} {slots n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {a b : ℕ} {forbidden : List ℕ}
    (first : BernsteinQuiet P slots n m T ε G S start a forbidden)
    (second : BernsteinQuiet P slots n m T ε G S
      ((bernsteinRoutedStep slots P n m T ε G S)^[a] start) b forbidden),
    BernsteinQuiet P slots n m T ε G S start (a+b) forbidden) ∧
  (∀ (pre code post : OnlineProgram) (slots n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (ticks : ℕ) (forbidden : List ℕ)
    (excluded : ∀ pc ∈ forbidden, pc < pre.length ∨ pre.length+code.length ≤ pc),
    let guarded := onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    let P := pre++code++post
    endpoint.done = false → endpoint.machine.halted = false → endpoint.history.2.2 = s.history.2.2 →
      BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread) = (endpoint,unread)) ∧
  (∀ (P : OnlineProgram) (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (ω : BucketTape) (s : InteractionState) (unread : Fin (slots+1) → BucketTape) (ticks : ℕ)
    (closed : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.history.2.2 = s.history.2.2),
    ∀ i ≤ ticks,
      (bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread) =
      ((onlineStep P n m 0 T ε G false S ω)^[i] s,unread)) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden),
    ∀ i < ticks, ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1 ∉ schedulerDrawStates P) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden) (ω : BucketTape),
    ∀ i ≤ ticks, (bernsteinRoutedStep slots P n m T ε G S)^[i] start =
      ((onlineStep P n m 0 T ε G false S ω)^[i] start.1,start.2)) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden) (ω : BucketTape),
    ((onlineStep P n m 0 T ε G false S ω)^[ticks] start.1).history.2.2 = start.1.history.2.2) ∧
  (∀ {P : OnlineProgram} {slots n m T atTime ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {s next : BernsteinRoutedState slots}
    (prior : BernsteinCheckpointTime P slots n m T ε G S full atTime s)
    (steps : (bernsteinRoutedStep slots P n m T ε G S)^[ticks] s = next),
    BernsteinCheckpointTime P slots n m T ε G S full (ticks+atTime) next) ∧
  (∀ {P : OnlineProgram} {slots n m T atTime : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {s : BernsteinRoutedState slots}
    (exit : BernsteinCheckpointTime P slots n m T ε G S full atTime s) (leave : ℕ),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let before := step^[leave] s
    BernsteinCheckpointTime P slots n m T ε G S full (leave+atTime+1) (step before))) :=
  scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1

private theorem BernsteinCheckpointTime.extend : (∀ {P : OnlineProgram} {slots n m T atTime ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {s next : BernsteinRoutedState slots}
    (prior : BernsteinCheckpointTime P slots n m T ε G S full atTime s)
    (steps : (bernsteinRoutedStep slots P n m T ε G S)^[ticks] s = next),
    BernsteinCheckpointTime P slots n m T ε G S full (ticks+atTime) next) :=
  scheduler_quiet_control_specifications.2.2.2.2.2.2.1

private theorem BernsteinCheckpointTime.publish : (∀ {P : OnlineProgram} {slots n m T atTime : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {s : BernsteinRoutedState slots}
    (exit : BernsteinCheckpointTime P slots n m T ε G S full atTime s) (leave : ℕ),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let before := step^[leave] s
    BernsteinCheckpointTime P slots n m T ε G S full (leave+atTime+1) (step before)) :=
  scheduler_quiet_control_specifications.2.2.2.2.2.2.2

private theorem initialSamplerEdits_onlyBirths : (∀ (batches : List PieceBatch),
    ∀ edit ∈ initialSamplerEdits batches, edit.isBirth) :=
  scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem StoredChild.preserve_bank : (∀ {regs : List (Bool × ℕ)} {s t q : ArithmeticState} {ctx : ℕ}
    (saved : StoredChild regs (atContext s ctx) q) (base : t.nr 56 = s.nr 56) (bits : t.nr 2 = s.nr 2)
    (nat : contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx)
    (real : contextBankView t.rm (s.nr 56) (s.nr 2) ctx = contextBankView s.rm (s.nr 56) (s.nr 2) ctx),
    StoredChild regs (atContext t ctx) q) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem BernsteinRootBufferFrame.trans {buffer s q t : ArithmeticState}
    (first : BernsteinRootBufferFrame buffer s q) (last : BernsteinRootBufferFrame buffer q t) :
    BernsteinRootBufferFrame buffer s t := by
  refine ⟨last.floor.trans first.floor,last.metadata.trans first.metadata,?_,?_⟩
  · intro j
    have same : metadataHead (atContext q 1) = metadataHead (atContext s 1) := by
      simp [metadataHead,atContext,first.metadata]
    have equality := last.descriptor j
    rw [same] at equality
    exact equality.trans (first.descriptor j)
  · intro j lo hi i start stop
    obtain ⟨leftNat,leftReal⟩ := first.input j lo hi i start stop
    obtain ⟨rightNat,rightReal⟩ := last.input j lo hi i start stop
    exact ⟨rightNat.trans leftNat,rightReal.trans leftReal⟩

private theorem BernsteinRootBufferFrame.administrative {buffer s t : ArithmeticState}
    (frame : SchedulerAdministrativeFrame s t)
    (descriptorAbove : 3*s.nm 0 < metadataHead (atContext s 1))
    (descriptorBelow : metadataHead (atContext s 1)+9 ≤ s.nr 56)
    (inputAbove : ∀ j, 17 ≤ j → j ≤ 20 → 3*s.nm 0 < buffer.nr j)
    (inputBelow : ∀ j, 17 ≤ j → j ≤ 20 → buffer.nr j+buffer.nr (j+4) ≤ s.nr 56) :
    BernsteinRootBufferFrame buffer s t := by
  apply BernsteinRootBufferFrame.of_arrays frame.offset frame.metadata
  rintro i (⟨start,stop⟩ | ⟨j,lo,hi,start,stop⟩)
  · exact frame.arrays i (descriptorAbove.trans_le start) (stop.trans_le descriptorBelow)
  · exact frame.arrays i ((inputAbove j lo hi).trans_le start) (stop.trans_le (inputBelow j lo hi))

private theorem BernsteinRootBufferFrame.private_activation {buffer s t : ArithmeticState} {lo hi slot allocation : ℕ}
    (frame : SchedulerPrivateArrays lo hi slot s t allocation) (floor : t.nr 56 = s.nr 56)
    (sampler : 2 ≤ slot)
    (descriptorAbove : lo < metadataHead (atContext s 1))
    (descriptorBelow : metadataHead (atContext s 1)+9 ≤ min hi (s.nr 56))
    (inputAbove : ∀ j, 17 ≤ j → j ≤ 20 → lo < buffer.nr j)
    (inputBelow : ∀ j, 17 ≤ j → j ≤ 20 → buffer.nr j+buffer.nr (j+4) ≤ min hi (s.nr 56))
    (afterMetadata : ∀ j, 17 ≤ j → j ≤ 20 → metadataHead (atContext s slot)+9 ≤ buffer.nr j) :
    BernsteinRootBufferFrame buffer s t := by
  apply BernsteinRootBufferFrame.of_arrays floor frame.metadata
  rintro i (⟨start,stop⟩ | ⟨j,left,right,start,stop⟩)
  · apply frame.unchanged i (descriptorAbove.trans_le start)
      (stop.trans_le (descriptorBelow.trans (min_le_left _ _)))
      (stop.trans_le (descriptorBelow.trans (min_le_right _ _)))
    left
    unfold metadataHead at stop ⊢
    simp only [atContext,Function.update_self,Function.update_of_ne (by decide : (57 : ℕ) ≠ 1)] at stop ⊢
    omega
  · have room := inputBelow j left right
    exact frame.unchanged i ((inputAbove j left right).trans_le start)
      (stop.trans_le (room.trans (min_le_left _ _))) (stop.trans_le (room.trans (min_le_right _ _)))
      (.inr ((afterMetadata j left right).trans start))

private theorem BernsteinRootBufferFrame.sampler_replay {buffer s t : ArithmeticState} {bits lo hi slot allocation : ℕ}
    (frame : SchedulerPrivateArrays lo hi slot s t allocation) (floor : t.nr 56 = s.nr 56)
    (offset : s.nr 56 = 32*2^bits) (metadata : s.nr 57 = 8*2^bits)
    (packed : lo < 8*2^bits) (sampler : 2 ≤ slot) (slotFits : slot < 2^bits)
    (high : 18*2^bits ≤ hi)
    (rootInput : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ buffer.nr j)
    (rootEnd : ∀ j, 17 ≤ j → j ≤ 20 → buffer.nr j+buffer.nr (j+4) ≤ min hi (s.nr 56)) :
    BernsteinRootBufferFrame buffer s t := by
  have rootAddress : metadataHead (atContext s 1) = 8*2^bits+9 := by
    simp [metadataHead,atContext,metadata]
  have samplerAddress : metadataHead (atContext s slot) = 8*2^bits+9*slot := by
    simp [metadataHead,atContext,metadata]
  apply BernsteinRootBufferFrame.private_activation frame floor sampler
  · rw [rootAddress]
    omega
  · rw [rootAddress,offset]
    exact le_min (by omega) (by omega)
  · intro j lower upper
    have := rootInput j lower upper
    omega
  · exact rootEnd
  · intro j lower upper
    have := rootInput j lower upper
    rw [samplerAddress]
    omega

private theorem BernsteinReplayRegisters.administrative {bits : ℕ} {first : Bool} {s t : ArithmeticState}
    (prior : BernsteinReplayRegisters bits first s) (frame : SchedulerAdministrativeFrame s t) :
    BernsteinReplayRegisters bits first t :=
  ⟨frame.offset.trans prior.floor,frame.metadata.trans prior.descriptor,frame.logStride.trans prior.logStride,
    frame.initializeTag.trans prior.initializeTag⟩

private theorem BernsteinReplayRegisters.activation {bits lo hi slot allocation : ℕ} {first : Bool} {s t : ArithmeticState}
    (prior : BernsteinReplayRegisters bits first s) (frame : SchedulerPrivateArrays lo hi slot s t allocation)
    (offset : t.nr 56 = s.nr 56) : BernsteinReplayRegisters bits first t :=
  ⟨offset.trans prior.floor,frame.metadata.trans prior.descriptor,frame.logStride.trans prior.logStride,
    frame.initializeTag.trans prior.initializeTag⟩

private theorem BernsteinReplayParameters.administrative
    {bits : ℕ} {first : Bool} {η : ℝ} {s t : ArithmeticState}
    (prior : BernsteinReplayParameters bits first η s) (packed : 3*s.nm 0 < 8*2^bits)
    (frame : SchedulerAdministrativeFrame s t) : BernsteinReplayParameters bits first η t := by
  refine ⟨prior.registers.administrative frame,?_,?_⟩
  · rw [frame.metadata]
    have below : s.nr 57 < s.nr 56 := by
      rw [prior.registers.descriptor,prior.registers.floor]
      have positive : 0 < 2^bits := by positivity
      omega
    exact (frame.arrays _ (by simpa only [prior.registers.descriptor] using packed) below).2.trans prior.tolerance
  · simpa only [frame.inputCursor] using prior.inputBase

private theorem BernsteinReplayParameters.activation
    {bits lo hi slot allocation : ℕ} {first : Bool} {η : ℝ} {s t : ArithmeticState}
    (prior : BernsteinReplayParameters bits first η s) (packed : lo < 8*2^bits)
    (input : 18*2^bits ≤ hi) (selected : 2 ≤ slot)
    (frame : SchedulerPrivateArrays lo hi slot s t allocation) (floor : t.nr 56 = s.nr 56) :
    BernsteinReplayParameters bits first η t := by
  refine ⟨prior.registers.activation frame floor,?_,?_⟩
  · have positive : 0 < 2^bits := by positivity
    have above : lo < s.nr 57 := by rwa [prior.registers.descriptor]
    have below : s.nr 57 < hi := by rw [prior.registers.descriptor]; omega
    have unbanked : s.nr 57 < s.nr 56 := by
      rw [prior.registers.descriptor,prior.registers.floor]
      omega
    have outside : s.nr 57 < metadataHead (atContext s slot) := by
      simp only [metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1)]
      omega
    rw [frame.metadata]
    exact (frame.unchanged _ above below unbanked (.inl outside)).2.trans prior.tolerance
  · rw [frame.base]
    exact prior.inputBase.trans (Nat.le_add_right _ _)

private theorem BernsteinRootBuffers.keep_through_scan
    {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m bits : ℕ}
    {φ η : ℝ} {G : Graph} {origin s t root : ArithmeticState} {first : Bool}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G origin root)
    (prior : BernsteinRootBufferFrame saved.buffer origin s)
    (parameters : BernsteinReplayParameters bits first η s)
    (inputAbove : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ saved.buffer.nr j)
    (packed : 3*s.nm 0 < 8*2^bits) (frame : SchedulerAdministrativeFrame s t) :
    BernsteinReplayParameters bits first η t ∧ BernsteinRootBufferFrame saved.buffer origin t := by
  have registers := parameters.registers
  have address : metadataHead (atContext s 1) = 8*2^bits+9 := by simp [metadataHead,atContext,registers.descriptor]
  have room (j : ℕ) (lo : 17 ≤ j) (hi : j ≤ 20) :
      saved.buffer.nr j+saved.buffer.nr (j+4) ≤ s.nr 56 := by
    rw [prior.floor,← saved.floor]
    exact saved.input.reserved j lo hi
  refine ⟨parameters.administrative packed frame,
    prior.trans (BernsteinRootBufferFrame.administrative frame ?_ ?_ ?_ room)⟩
  · rw [address]; omega
  · rw [address,registers.floor]
    have positive : 0 < 2^bits := by positivity
    omega
  · intro j lo hi
    have lower := inputAbove j lo hi
    omega

private theorem BernsteinRootBuffers.keep_through_sampler
    {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m bits lo hi slot allocation : ℕ}
    {φ η : ℝ} {G : Graph} {origin s t root : ArithmeticState} {first : Bool}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G origin root)
    (prior : BernsteinRootBufferFrame saved.buffer origin s)
    (parameters : BernsteinReplayParameters bits first η s)
    (inputAbove : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ saved.buffer.nr j)
    (inputBelow : ∀ j, 17 ≤ j → j ≤ 20 → saved.buffer.nr j+saved.buffer.nr (j+4) ≤ hi)
    (base : 18*2^bits ≤ hi) (packed : lo < 8*2^bits)
    (child : 2 ≤ slot) (fits : slot < 2^bits)
    (frame : SchedulerPrivateArrays lo hi slot s t allocation) (floor : t.nr 56 = s.nr 56) :
    BernsteinReplayParameters bits first η t ∧ BernsteinRootBufferFrame saved.buffer origin t := by
  have registers := parameters.registers
  refine ⟨parameters.activation packed base child frame floor,prior.trans (BernsteinRootBufferFrame.sampler_replay frame floor
    registers.floor registers.descriptor packed child fits base inputAbove ?_)⟩
  intro j lower upper
  apply le_min (inputBelow j lower upper)
  rw [prior.floor,← saved.floor]
  exact saved.input.reserved j lower upper

def BernsteinReplayAccount.start
    {birthRate eraseRate baseRecords baseWork inputBase : ℕ} {s : ArithmeticState}
    (charge : SchedulerPrefixCharge 0 0 birthRate eraseRate baseRecords 0 0 baseWork)
    (allocated : charge.accounts.length+2 = s.nr 59)
    (cursor : s.nr 58 ≤ inputBase+4*baseRecords) :
    BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase 0 0 s := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa only [Nat.add_zero] using charge
  · exact allocated
  · simpa only [Nat.add_zero] using cursor

def BernsteinReplayAccount.administrative
    {birthRate eraseRate baseRecords baseWork inputBase records available work : ℕ}
    {s t : ArithmeticState}
    (a : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase records work s)
    (paid : records ≤ available) (frame : SchedulerAdministrativeFrame s t) :
    BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase available work t :=
  ⟨a.charge.skip paid frame.allocation,
    bernsteinReplay_cursor_admin frame a.inputCursor (Nat.add_le_add_left paid _)⟩

def BernsteinReplayAccount.birth
    {birthRate eraseRate baseRecords baseWork inputBase records work key ticks lower upper slot : ℕ}
    {parents : List ℕ} {edges : Graph} {s t : ArithmeticState}
    (a : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase records work s)
    (frame : SchedulerPrivateArrays lower upper slot s t (childInputCells parents.length edges.length))
    (allocation : t.nr 59 = s.nr 59+1)
    (paid : ticks ≤ birthRate*pieceEditRecords (.create key parents edges)) :
    BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
      (records+pieceEditRecords (.create key parents edges)) (work+ticks) t := by
  refine ⟨?_,?_⟩
  · rw [allocation]
    exact a.charge.birth paid
  · simpa only [Nat.add_assoc] using bernsteinReplay_cursor_birth (key := key) frame a.inputCursor

def BernsteinReplayAccount.erase
    {birthRate eraseRate baseRecords baseWork inputBase records work key id ticks lower upper slot : ℕ}
    {s t : ArithmeticState}
    (a : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase records work s)
    (frame : SchedulerPrivateArrays lower upper slot s t)
    (charge : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork
      (records+pieceEditRecords (.eraseEdge key id)) (work+ticks) (t.nr 59)) :
    BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
      (records+pieceEditRecords (.eraseEdge key id)) (work+ticks) t := by
  refine ⟨charge,?_⟩
  simpa only [Nat.add_assoc] using bernsteinReplay_cursor_erase (key := key) (id := id) frame a.inputCursor

private theorem BernsteinParkedReplay.inputEnd
    {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits time : ℕ} {first : Bool} {ε φ η : ℝ} {G : Graph}
    {S : Strategy} {full unread : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState}
    (parked : BernsteinParkedReplay P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root time s unread) (j : ℕ) (lo : 17 ≤ j) (hi : j ≤ 20) :
    parked.saved.buffer.nr j+parked.saved.buffer.nr (j+4) ≤ s.machine.nr 58 :=
  (parked.reservation.occupied_le lo hi).trans (parked.reservation.ends j lo hi)

private theorem bernsteinInitialReplay_only_create
    (pieces : List PieceBatch) (edit : PieceEdit) (member : edit ∈ initialSamplerEdits pieces) :
    ∃ key parents edges, edit = .create key parents edges := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp member
  exact ⟨b.checkpoint.key,b.checkpoint.parent,b.checkpoint.live,rfl⟩

def BernsteinReplayExit.of_certified {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {replayEntry : ℕ} {regs : List (Bool × ℕ)} {C φ ε A : ℝ} {B : ResourceBounds}
    {bits floor slots n m maxBirth strength childPC limit : ℕ} {first : Bool}
    {s : InteractionState} {tapes : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {report : Graph} (pieces samplers : List PieceBatch)
    (cursor : SchedulerPassInvariant regs replayEntry childPC bits 1 floor report
      ⟨0,fun _ => 0,samplers⟩ [] s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) cursor.pieces tapes authority)
    (mem : BernsteinReplayMemory first limit origin s.machine)
    (registers : BernsteinReplayRegisters bits first s.machine) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (rootStored : StoredChild regs (atContext origin 1) root)
    (related : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (valid : ValidGraph n s.G) (capacity : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels) :
    BernsteinReplayExit replayEntry regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority where
  report := report
  root := root
  pieces := pieces
  samplers := samplers
  cursor := cursor
  archive := archive
  rootParked := by
    have tag := registers.initializeTag
    cases first
    · have bank := mem.root
      simp only [Bool.false_eq_true,if_false] at tag bank
      exact Or.inl ⟨tag,rootStored.preserve_bank mem.offset mem.width bank.1 bank.2⟩
    · exact Or.inr ⟨tag,origin,rootStored,mem.root⟩
  related := related
  valid := valid
  cap := capacity
  unit := unit
  decomposition := decomposition
  uniformSize := uniform
  widthRoom := by have := mem.allocation; have := mem.limitFits; omega
  outputRoom := by
    rw [cursor.cursor.offset]
    exact (bernsteinReplay_geometry cursor archive.forget_authority mem
      (cursor.cursor.offset.symm.trans registers.floor) registers.descriptor packed).1
  metadataRoom := by
    rw [cursor.cursor.offset]
    exact (bernsteinReplay_geometry cursor archive.forget_authority mem
      (cursor.cursor.offset.symm.trans registers.floor) registers.descriptor packed).2.2

/-- Quantify only over completed prefixes of the installed replay. Local
allocation checks can then be summed without unfolding the interpreter. -/
private theorem bernstein59_issued_slots_mono
    (step : InteractionState → InteractionState) (s : InteractionState) (ticks : ℕ)
    (check : ∀ i < ticks, ((step^[i]) s).machine.nr 59 ≤ ((step^[i+1]) s).machine.nr 59) :
    ∀ lo hi, lo ≤ hi → hi ≤ ticks →
      ((step^[lo]) s).machine.nr 59 ≤ ((step^[hi]) s).machine.nr 59 := by
  intro lo hi bounds
  induction hi, bounds using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ i _ ih =>
    intro within
    exact (ih (by omega)).trans (check i (by omega))

private theorem bernstein59_initial_activation
    {β : PieceEdit → Prop} (pieces : List PieceBatch)
    (activate : ∀ key parents edges, .create key parents edges ∈ initialSamplerEdits pieces →
      β (.create key parents edges)) :
    ∀ edit ∈ initialSamplerEdits pieces, β edit := by
  intro edit member
  obtain ⟨key,parents,edges,rfl⟩ := bernsteinInitialReplay_only_create pieces edit member
  exact activate key parents edges member

/-- Run the normalized first report through the actual certified replay.
A first report contains only creations, so dispatch needs a birth handler
and the administrative invariant, independent of the later erase handler. -/
private theorem bernstein59_execute_initial_frame
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ)
    (regs : List (Bool × ℕ)) (ε η : ℝ) (B : ResourceBounds) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (pieces : List PieceBatch) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (origin : ArithmeticState)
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
    (rootFits : 1 < 2^bits)
    (decoded : decodeEdits rows.length rows = some (initialSamplerEdits pieces))
    (valid : applyPieceEdits [] (initialSamplerEdits pieces) =
      some (((initialSamplerEdits pieces).foldl advancePieceBatches []).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount (initialSamplerEdits pieces),fun _ => 0,[]⟩ (initialSamplerEdits pieces) s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (memory : BernsteinReplayMemory true limit origin s.machine)
    (allocation : s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ≤ limit)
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
    (arenaFloor : floor = 32*2^bits) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (arenaRegisters : ∀ q unread, Keep q unread → q.machine.nr 57 = 8*2^bits ∧ q.machine.nr 41 = 8*2^bits)
    (activateBirth : ∀ scan key parents edges rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan
        (.create key parents edges::rest) q),
      .create key parents edges ∈ initialSamplerEdits pieces →
      BernsteinReplayEdits scan (.create key parents edges::rest)
        ((initialSamplerEdits pieces).foldl advancePieceBatches []) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory true limit origin q.machine → Keep q unread → Observe q state.pieces unread →
      q.machine.nr 59+(.create key parents edges::rest).countP PieceEdit.creates ≤ limit →
      .remove key ∉ rest →
      ∀ records : ℕ,
      records+pieceEditRecords (.create key parents edges) ≤ frameRecordCount (initialSamplerEdits pieces) →
      q.machine.nr 58 ≤ s.machine.nr 58+4*records →
      ∃ ticks, let advanced := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
        ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan (.create key parents edges)) rest advanced.1,
          BernsteinSamplerArchive strength maxBirth slots B η next.pieces advanced.2 authority ∧
          BernsteinReplayMemory true limit origin advanced.1.machine ∧
          advanced.1.outputs = q.outputs ∧ advanced.1.G = q.G ∧ advanced.1.work = q.work+ticks ∧
          advanced.1.machine.nr 59 = q.machine.nr 59+1 ∧
          ticks ≤ activationRate*pieceEditRecords (.create key parents edges) ∧ Keep advanced.1 advanced.2 ∧
          advanced.1.machine.nr 58 ≤ s.machine.nr 58+4*(records+pieceEditRecords (.create key parents edges)) ∧
          Observe advanced.1 next.pieces advanced.2) :
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ finished : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          ⟨0,fun _ => 0,(initialSamplerEdits pieces).foldl advancePieceBatches []⟩ [] t.1,
        BernsteinSamplerArchive strength maxBirth slots B η finished.pieces t.2 authority ∧
        BernsteinReplayMemory true limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧ ∃ administrative active,
          t.1.work = s.work+administrative+active ∧
          administrative ≤ (28*bits+158)*(initialSamplerEdits pieces).length+
            (8*bits+75)*ready.pieces.retirementRows (initialSamplerEdits pieces)+(8*bits+25) ∧
          active ≤ activationRate*frameRecordCount (initialSamplerEdits pieces) ∧
          t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧ Observe t.1 finished.pieces t.2 := by
  let Account (records _ : ℕ) {pieces : List PieceBatch} {machine : ArithmeticState}
      (_ : SchedulerLiveLedger regs pieces machine) := machine.nr 58 ≤ s.machine.nr 58+4*records
  have completed := bernsteinExecuteFrame_certified P scanPre scanPost replayPre replayPost retirePre retirePost
    gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate regs
    ε η B G rows S ω (initialSamplerEdits pieces) [] s tapes true origin scanBlock retireBlock replayBlock
    coordinator scanAbove retireAbove replayAbove «protected» protection rootFits decoded valid ready archive memory allocation Keep keepInitially keepAdmin
    Observe observeInitially observeAdmin
    Account (by simp [Account])
    (by
      intro records spent available before after q r old next ordered frame retained credit
      change r.nr 58 ≤ s.machine.nr 58+4*available
      rw [frame.inputCursor]
      exact credit.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 ordered) _))
    arenaFloor packed arenaRegisters
    (by
      intro scan edit rest q unread state member editsInvariant stored mem kept observed budget remaining records work fits credit
      obtain ⟨key,parents,edges,rfl⟩ := bernsteinInitialReplay_only_create pieces edit member
      obtain ⟨ticks,next,archive',mem',outputs,graph,charged,issued,rate,keep,room,nextObservation⟩ :=
        activateBirth scan key parents edges rest q unread state member editsInvariant stored mem kept observed budget remaining records fits credit
      refine ⟨ticks,next,archive',mem',outputs,graph,charged,?_,fun _ => rate,keep,room,nextObservation⟩
      simpa [PieceEdit.creates] using issued)
  obtain ⟨ticks,finished,archive',mem',outputs,graph,issued,keep,administrative,active,work,scan,charge,credit,observed⟩ := completed
  exact ⟨ticks,finished,archive',mem',outputs,graph,issued,keep,administrative,active,work,scan,charge rfl,credit,observed⟩

private theorem Bernstein59ParkedAt.advance_admin
    {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits ticks : ℕ} {first : Bool} {ε φ η : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState} {ω : BucketTape}
    (before : Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      first ε φ η G S full origin root s unread)
    (packed : 3*s.machine.nm 0 < 8*2^bits) :
    let step := onlineStep P n m 0 T ε G false S ω
    let next := step^[ticks] s
    next.history.2.2 = s.history.2.2 →
    SchedulerAdministrativeFrame s.machine next.machine →
    (∀ i < ticks, let q := step^[i] s
      q.machine.pc = pieceEntry → q.machine.nr 1 < next.machine.nr 59) →
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      first ε φ η G S full origin root next unread := by
  let step := onlineStep P n m 0 T ε G false S ω
  let next := step^[ticks] s
  dsimp only
  intro history frame visits
  obtain ⟨time,⟨prior⟩⟩ := before
  have allocation : s.machine.nr 59 ≤ next.machine.nr 59 := frame.allocation.ge
  have atTime := prior.reach.advance_of_allocated_visits history allocation visits
  obtain ⟨parameters,rootFrame⟩ := prior.saved.keep_through_scan prior.rootFrame
    prior.parameters prior.inputAbove packed frame
  exact ⟨ticks+time,⟨⟨atTime,parameters,prior.saved,rootFrame,prior.inputAbove,
    prior.reservation.mono (by rw [frame.inputCursor])⟩⟩⟩

private theorem Bernstein59ParkedAt.arena_registers
    {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits : ℕ} {first : Bool} {ε φ η : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState}
    (saved : Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      first ε φ η G S full origin root s unread) :
    s.machine.nr 57 = 8*2^bits ∧ s.machine.nr 41 = 8*2^bits := by
  obtain ⟨_,⟨prior⟩⟩ := saved
  exact ⟨prior.parameters.registers.descriptor,prior.parameters.registers.logStride⟩

private theorem Bernstein59ParkedAt.advance_child
    {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits lower upper slot allocation : ℕ} {first : Bool} {ε φ η : ℝ}
    {G : Graph} {S : Strategy} {full unread after : Fin (slots+1) → BucketTape}
    {origin root : ArithmeticState} {s t : InteractionState} {time : ℕ}
    (before : BernsteinParkedReplay P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root time s unread)
    (reach : ∃ nextTime, BernsteinReplayReach P slots pieceEntry n m T ε G S full nextTime t after)
    (cutoff : upper = s.machine.nr 58) (packed : lower < 8*2^bits)
    (child : 2 ≤ slot) (fits : slot < 2^bits)
    (frame : SchedulerPrivateArrays lower upper slot s.machine t.machine allocation)
    (sameFloor : t.machine.nr 56 = s.machine.nr 56) :
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root t after := by
  obtain ⟨nextTime,atTime⟩ := reach
  have below : ∀ j, 17 ≤ j → j ≤ 20 → before.saved.buffer.nr j+before.saved.buffer.nr (j+4) ≤ upper := by
    rw [cutoff]
    exact before.inputEnd
  have base : 18*2^bits ≤ upper := by rw [cutoff]; exact before.parameters.inputBase
  obtain ⟨parameters,rootFrame⟩ := before.saved.keep_through_sampler before.rootFrame before.parameters
    before.inputAbove below base packed child fits frame sameFloor
  exact ⟨nextTime,⟨⟨atTime,parameters,before.saved,rootFrame,before.inputAbove,
    before.reservation.mono (frame.base.symm ▸ Nat.le_add_right _ _)⟩⟩⟩

private theorem Bernstein59ParkedAt.advance_erase
    {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits lower upper slot : ℕ} {first : Bool} {ε φ η : ℝ}
    {G : Graph} {S : Strategy} {full unread after : Fin (slots+1) → BucketTape}
    {origin root : ArithmeticState} {s t : InteractionState} {time : ℕ}
    (before : BernsteinParkedReplay P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root time s unread)
    (reach : ∃ nextTime, BernsteinReplayReach P slots pieceEntry n m T ε G S full nextTime t after)
    (below : ∀ j, 17 ≤ j → j ≤ 20 → before.saved.buffer.nr j+before.saved.buffer.nr (j+4) ≤ upper)
    (base : 18*2^bits ≤ upper) (packed : lower < 8*2^bits) (child : 2 ≤ slot) (fits : slot < 2^bits)
    (frame : SchedulerPrivateArrays lower upper slot s.machine t.machine)
    (sameFloor : t.machine.nr 56 = s.machine.nr 56) :
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root t after := by
  obtain ⟨nextTime,atTime⟩ := reach
  obtain ⟨parameters,rootFrame⟩ := before.saved.keep_through_sampler before.rootFrame before.parameters
    before.inputAbove below base packed child fits frame sameFloor
  exact ⟨nextTime,⟨⟨atTime,parameters,before.saved,rootFrame,before.inputAbove,
    before.reservation.mono (by rw [frame.base,Nat.add_zero])⟩⟩⟩

/-- Turn the terminal cursor of the certified first replay into the actual
initial publication input. Preserve the charged scans and sampler work,
the logical piece correspondence, and the absolute execution time. -/
private theorem bernstein59_first_pass_exit
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {replayEntry pieceEntry childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G rows : Graph} {S : Strategy}
    {full tapes : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState} {arrival : ℕ} {pieces : List PieceBatch}
    (permanent : Fin (slots+1))
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (initialTime : BernsteinCheckpointTime P slots n m T ε G S full arrival (s,tapes))
    (initialEmpty : s.outputs = [])
    (inputValid : ValidGraph n s.G) (inputCapacity : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (related : List.Forall₂ SamplerMatchesPiece pieces
      ((initialSamplerEdits pieces).foldl advancePieceBatches []))
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels)
    (replayed :
      ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
        ∃ cursor : SchedulerPassInvariant regs replayEntry childPC bits 1 floor rows
            ⟨0,fun _ => 0,(initialSamplerEdits pieces).foldl advancePieceBatches []⟩ [] t.1,
          BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) cursor.pieces t.2 authority ∧
          BernsteinReplayMemory true limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
          t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
          Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
            true ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
          t.2 permanent = tapes permanent ∧
          ∃ admin active, t.1.work = s.work+admin+active ∧
            admin ≤ (28*bits+158)*(initialSamplerEdits pieces).length+(8*bits+25) ∧
            active ≤ activationRate*frameRecordCount (initialSamplerEdits pieces) ∧
            t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧ Observe t.1 cursor.pieces t.2) :
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ exit : BernsteinReplayExit replayEntry regs C φ ε A B bits floor slots n m maxBirth strength childPC t.1 t.2 authority,
        exit.root = root ∧ exit.pieces = pieces ∧ exit.samplers = (initialSamplerEdits pieces).foldl advancePieceBatches [] ∧
        BernsteinCheckpointTime P slots n m T ε G S full (ticks+arrival) t ∧ t.1.outputs = [] ∧
        t.1.G = s.G ∧ t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
        Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
          true ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
        t.2 permanent = tapes permanent ∧
        Observe t.1 exit.cursor.pieces t.2 ∧
        BernsteinReplayMemory true limit origin t.1.machine ∧
        t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧
        t.1.work ≤ s.work+(28*bits+158)*(initialSamplerEdits pieces).length+
          (8*bits+25)+activationRate*frameRecordCount (initialSamplerEdits pieces) := by
  obtain ⟨ticks,cursor,archive,memory,outputs,graph,issued,kept,rootTape,admin,active,work,scan,charge,credit,observed⟩ := replayed
  let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
  have evidence := kept
  obtain ⟨_,⟨prior⟩⟩ := evidence
  have validResult : ValidGraph n t.1.G := graph ▸ inputValid
  have capResult : t.1.G.length ≤ m := graph ▸ inputCapacity
  have unitResult : UnweightedInput t.1.G := graph ▸ unit
  have decomposed : ValidDecomposition C φ n m t.1.G (pieces.map PieceBatch.checkpoint) := graph ▸ decomposition
  let samplers := (initialSamplerEdits pieces).foldl advancePieceBatches []
  let exit := BernsteinReplayExit.of_certified pieces samplers cursor archive memory
    prior.parameters.registers packed prior.saved.parked related validResult capResult unitResult decomposed uniform
  refine ⟨ticks,exit,rfl,rfl,rfl,initialTime.extend rfl,outputs.trans initialEmpty,graph,issued,
    kept,rootTape,observed,memory,credit,?_⟩
  change t.1.work = s.work+admin+active at work
  change t.1.work ≤ _
  omega

private theorem bernstein59_later_pass_exit
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {replayEntry pieceEntry childPC bits floor slots limit n m T strength maxBirth birthRate eraseRate : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G rows : Graph} {S : Strategy}
    {full tapes : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState} {arrival baseRecords baseWork inputBase scanBudget : ℕ}
    {pieces batches : List PieceBatch} {edits : List PieceEdit}
    (permanent : Fin (slots+1))
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (Lifetime : ∀ {children : List PieceBatch} {q : ArithmeticState},
      SchedulerLiveLedger regs children q → List ChildWorkAccount → Prop)
    (time : BernsteinCheckpointTime P slots n m T ε G S full arrival (s,tapes))
    (valid : ValidGraph n s.G) (cap : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (related : List.Forall₂ SamplerMatchesPiece pieces (edits.foldl advancePieceBatches batches))
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels)
    (replayed :
      ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
        ∃ cursor : SchedulerPassInvariant regs replayEntry childPC bits 1 floor rows
            ⟨0,fun _ => 0,edits.foldl advancePieceBatches batches⟩ [] t.1,
          BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) cursor.pieces t.2 authority ∧
          BernsteinReplayMemory false limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
          t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
          Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
            false ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
          t.2 permanent = tapes permanent ∧
          ∃ admin active, t.1.work = s.work+admin+active ∧
            admin ≤ scanBudget ∧
            (∃ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
              (frameRecordCount edits) active t.1.machine, Lifetime cursor.pieces account.charge.charge.accounts) ∧
            Observe t.1 cursor.pieces t.2) :
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ exit : BernsteinReplayExit replayEntry regs C φ ε A B bits floor slots n m maxBirth strength childPC t.1 t.2 authority,
        exit.root = root ∧ exit.pieces = pieces ∧
        BernsteinCheckpointTime P slots n m T ε G S full (ticks+arrival) t ∧
        t.1.outputs = s.outputs ∧ t.1.G = s.G ∧ t.1.machine.nr 63 = 2 ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
        Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
          false ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
        t.2 permanent = tapes permanent ∧
        BernsteinReplayMemory false limit origin t.1.machine ∧
        ∃ admin active, t.1.work = s.work+admin+active ∧
          admin ≤ scanBudget ∧
          (∃ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
            (frameRecordCount edits) active t.1.machine, Lifetime exit.cursor.pieces account.charge.charge.accounts) ∧
          Observe t.1 exit.cursor.pieces t.2 := by
  obtain ⟨ticks,cursor,archive,memory,outputs,graph,issued,kept,rootTape,admin,active,work,adminBound,account,observed⟩ := replayed
  let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
  change t.1.G = s.G at graph
  have evidence := kept
  obtain ⟨_,⟨prior⟩⟩ := evidence
  have validResult : ValidGraph n t.1.G := by rw [graph]; exact valid
  have capResult : t.1.G.length ≤ m := by rw [graph]; exact cap
  have unitResult : UnweightedInput t.1.G := by rw [graph]; exact unit
  have decompResult : ValidDecomposition C φ n m t.1.G (pieces.map PieceBatch.checkpoint) := by
    rw [graph]
    exact decomposition
  let exit := BernsteinReplayExit.of_certified pieces (edits.foldl advancePieceBatches batches) cursor
    archive memory prior.parameters.registers packed prior.saved.parked related
    validResult capResult unitResult decompResult uniform
  have tag : t.1.machine.nr 63 = 2 := prior.parameters.registers.initializeTag
  exact ⟨ticks,exit,rfl,rfl,time.extend rfl,outputs,graph,tag,issued,
    kept,rootTape,memory,admin,active,work,adminBound,account,observed⟩

/-- Run the normalized initial frame with the parked-root invariant. The
runtime replay cursor becomes the input to the publication gate. -/
private theorem bernstein59_run_first_pass
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P decomposer scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (rootEntry pieceEntry gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ)
    (ε C φ A : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (pieces : List PieceBatch) (s : InteractionState) (full tapes : Fin (slots+1) → BucketTape)
    (origin root : ArithmeticState) (arrival : ℕ)
    (permanent : Fin (slots+1))
    (layoutScan : P = scanPre++(schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core++scanPost)
    (layoutRetire : P = retirePre++schedulerRetireCode retirePre.length scanPre.length++retirePost)
    (layoutReplay : P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birth).map .core++replayPost)
    (scanAbove : pieceEntry+1 ≤ scanPre.length) (retireAbove : pieceEntry+1 ≤ retirePre.length)
    (replayAbove : pieceEntry+1 ≤ replayPre.length)
    («protected» : List ℕ)
    (protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length gate erase birth).length)
    (rootFits : 1 < 2^bits)
    (decoded : decodeEdits rows.length rows = some (initialSamplerEdits pieces))
    (valid : applyPieceEdits [] (initialSamplerEdits pieces) =
      some (((initialSamplerEdits pieces).foldl advancePieceBatches []).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount (initialSamplerEdits pieces),fun _ => 0,[]⟩ (initialSamplerEdits pieces) s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ready.pieces tapes authority)
    (memory : BernsteinReplayMemory true limit origin s.machine)
    (available : s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ≤ limit)
    (time : BernsteinCheckpointTime P slots n m T ε G S full arrival (s,tapes))
    (inputValid : ValidGraph n s.G) (inputCap : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (empty : s.outputs = [])
    (related : List.Forall₂ SamplerMatchesPiece pieces ((initialSamplerEdits pieces).foldl advancePieceBatches []))
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (noRetire : ready.pieces.retirementRows (initialSamplerEdits pieces) = 0)
    (arenaFloor : floor = 32*2^bits) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels)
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
        pieceEntry+1 ≤ pc ∧ pc ∉ «protected») →
      Observe t next unread) :
    let η := ε*φ^5/(2*C^2)
    let Keep q view :=
      Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits true ε φ η G S full origin root q view ∧
      view permanent = tapes permanent
    Keep s tapes →
    (∀ scan key parents edges rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan
        (.create key parents edges::rest) q),
      .create key parents edges ∈ initialSamplerEdits pieces →
      BernsteinReplayEdits scan (.create key parents edges::rest)
        ((initialSamplerEdits pieces).foldl advancePieceBatches []) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory true limit origin q.machine → Keep q unread → Observe q state.pieces unread →
      q.machine.nr 59+(.create key parents edges::rest).countP PieceEdit.creates ≤ limit →
      .remove key ∉ rest →
      ∀ records : ℕ,
      records+pieceEditRecords (.create key parents edges) ≤ frameRecordCount (initialSamplerEdits pieces) →
      q.machine.nr 58 ≤ s.machine.nr 58+4*records →
      ∃ ticks, let advance := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
        ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan (.create key parents edges)) rest advance.1,
          BernsteinSamplerArchive strength maxBirth slots B η next.pieces advance.2 authority ∧
          BernsteinReplayMemory true limit origin advance.1.machine ∧
          advance.1.outputs = q.outputs ∧ advance.1.G = q.G ∧ advance.1.work = q.work+ticks ∧
          advance.1.machine.nr 59 = q.machine.nr 59+1 ∧
          ticks ≤ activationRate*pieceEditRecords (.create key parents edges) ∧ Keep advance.1 advance.2 ∧
          advance.1.machine.nr 58 ≤ s.machine.nr 58+4*(records+pieceEditRecords (.create key parents edges)) ∧
          Observe advance.1 next.pieces advance.2) →
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ exit : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC t.1 t.2 authority,
        exit.root = root ∧ exit.pieces = pieces ∧ exit.samplers = (initialSamplerEdits pieces).foldl advancePieceBatches [] ∧
        BernsteinCheckpointTime P slots n m T ε G S full (ticks+arrival) t ∧
        t.1.outputs = [] ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧
        Observe t.1 exit.cursor.pieces t.2 ∧
        BernsteinReplayMemory true limit origin t.1.machine ∧
        t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧
        t.1.work ≤ s.work+(28*bits+158)*(initialSamplerEdits pieces).length+
          (8*bits+25)+activationRate*frameRecordCount (initialSamplerEdits pieces) := by
  dsimp only
  let η := ε*φ^5/(2*C^2)
  let Keep q view :=
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits true ε φ η G S full origin root q view ∧
    view permanent = tapes permanent
  intro initialized birthHandler
  have run := bernstein59_execute_initial_frame P scanPre scanPost replayPre replayPost retirePre retirePost
    gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate regs ε η B G rows S ω
    pieces s tapes origin layoutScan layoutRetire layoutReplay (pieceEntry+1) scanAbove retireAbove replayAbove «protected» protection
    rootFits decoded valid ready archive memory available
    Keep initialized
    (by
      intro q unread ticks saved small
      dsimp only
      intro history frame window
      refine ⟨saved.1.advance_admin small history frame ?_,saved.2⟩
      intro i before
      dsimp only
      intro entered
      have below := window i before
      omega)
    Observe observeInitially observeAdmin arenaFloor packed (fun _ _ saved => saved.1.arena_registers) birthHandler
  obtain ⟨ticks,exit,rootEq,piecesEq,samplersEq,checkpoint,outputs,graph,issued,parked,rootTape,observed,memory',credit,work⟩ :=
    bernstein59_first_pass_exit (decomposer := decomposer) (rootEntry := rootEntry)
      (replayEntry := replayPre.length) (pieceEntry := pieceEntry) (childPC := childPC)
      (floor := floor) (strength := strength) (activationRate := activationRate)
      (rows := rows) (origin := origin) (root := root) (authority := authority)
      permanent Observe time empty inputValid inputCap unit related decomposition packed uniform (by
        obtain ⟨ticks,cursor,archive',memory',outputs,graph,issued,kept,admin,active,work,scan,charge,credit,observed⟩ := run
        rw [noRetire, Nat.mul_zero, Nat.add_zero] at scan
        exact ⟨ticks,cursor,archive',memory',outputs,graph,issued,kept.1,kept.2,admin,active,work,scan,charge,credit,observed⟩)
  exact ⟨ticks,exit,rootEq,piecesEq,samplersEq,checkpoint,outputs,graph,issued,⟨parked,rootTape⟩,observed,memory',credit,work⟩

/-- Publish the first checked replay, use its actual public work counter, and
anchor the new checkpoint to the original machine run. -/
private theorem bernstein59_publish_first
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate adminRate birthRate eraseRate elapsed : ℕ}
    {ε C φ A : ℝ} {B samplerBounds : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {full tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {nativeFirst : Snapshot}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC s tapes authority)
    (memory : BernsteinReplayMemory true limit origin s.machine)
    (sourceYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (rootMatches : ready.root = root.machine) (graphMatches : root.G = s.G)
    (rootOutput : root.outputs = [nativeFirst]) (unit : UnweightedInput G) (empty : s.outputs = [])
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (rootFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (position : BernsteinCheckpointTime P slots n m T ε G S full elapsed (s,tapes))
    (budget : ((s.work+bernsteinReplayExitTicks s.machine+1 : ℕ) : ℝ) ≤ initBudget B n m ε) :
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = [frame] ∧ (frame.work : ℝ) ≤ initBudget B n m ε ∧
      BernsteinCheckpointTime P slots n m T ε G S full (ticks+elapsed+1) out ∧
      (∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth strength limit
        rootRate adminRate birthRate eraseRate G S strategy tape full frame frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = List.replicate (out.1.machine.nr 59-2) ⟨0,0,0,0⟩) ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine := by
  obtain ⟨outputs,work,checkpoint,allocation,registers⟩ := ready.publish_initial
    (rootRate := rootRate) (adminRate := adminRate) (birthRate := birthRate) (eraseRate := eraseRate)
    ω replay gate restore publish memory sourceYield rootMatches graphMatches rootOutput unit empty allocated
      source nonnegative beforeRoot rootFrame metadata position.reached
  dsimp only at outputs work checkpoint ⊢
  refine ⟨outputs,?_,position.publish (bernsteinReplayExitTicks s.machine),checkpoint,allocation,registers⟩
  rw [work]
  simpa only [Nat.add_assoc] using budget

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch

private theorem AdaptiveRefresh.Main.Reduction.scheduler_runtime_first_pass_specifications :
  (∀ {buffer s t : ArithmeticState}
    (frame : SchedulerAdministrativeFrame s t)
    (descriptorAbove : 3*s.nm 0 < metadataHead (atContext s 1))
    (descriptorBelow : metadataHead (atContext s 1)+9 ≤ s.nr 56)
    (inputAbove : ∀ j, 17 ≤ j → j ≤ 20 → 3*s.nm 0 < buffer.nr j)
    (inputBelow : ∀ j, 17 ≤ j → j ≤ 20 → buffer.nr j+buffer.nr (j+4) ≤ s.nr 56),
    BernsteinRootBufferFrame buffer s t) ∧
  (∀ {buffer s t : ArithmeticState} {bits lo hi slot allocation : ℕ}
    (frame : SchedulerPrivateArrays lo hi slot s t allocation) (floor : t.nr 56 = s.nr 56)
    (offset : s.nr 56 = 32*2^bits) (metadata : s.nr 57 = 8*2^bits)
    (packed : lo < 8*2^bits) (sampler : 2 ≤ slot) (slotFits : slot < 2^bits)
    (high : 18*2^bits ≤ hi)
    (rootInput : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ buffer.nr j)
    (rootEnd : ∀ j, 17 ≤ j → j ≤ 20 → buffer.nr j+buffer.nr (j+4) ≤ min hi (s.nr 56)),
    BernsteinRootBufferFrame buffer s t) ∧
  (∀ {bits : ℕ} {first : Bool} {s t : ArithmeticState}
    (prior : BernsteinReplayRegisters bits first s) (frame : SchedulerAdministrativeFrame s t),
    BernsteinReplayRegisters bits first t) ∧
  (∀ {bits lo hi slot allocation : ℕ} {first : Bool} {s t : ArithmeticState}
    (prior : BernsteinReplayRegisters bits first s) (frame : SchedulerPrivateArrays lo hi slot s t allocation)
    (offset : t.nr 56 = s.nr 56),
    BernsteinReplayRegisters bits first t) ∧
  (∀ {bits : ℕ} {first : Bool} {η : ℝ} {s t : ArithmeticState}
    (prior : BernsteinReplayParameters bits first η s) (packed : 3*s.nm 0 < 8*2^bits)
    (frame : SchedulerAdministrativeFrame s t),
    BernsteinReplayParameters bits first η t) ∧
  (∀ {bits lo hi slot allocation : ℕ} {first : Bool} {η : ℝ} {s t : ArithmeticState}
    (prior : BernsteinReplayParameters bits first η s) (packed : lo < 8*2^bits)
    (input : 18*2^bits ≤ hi) (selected : 2 ≤ slot)
    (frame : SchedulerPrivateArrays lo hi slot s t allocation) (floor : t.nr 56 = s.nr 56),
    BernsteinReplayParameters bits first η t) ∧
  (∀ {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m bits : ℕ}
    {φ η : ℝ} {G : Graph} {origin s t root : ArithmeticState} {first : Bool}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G origin root)
    (prior : BernsteinRootBufferFrame saved.buffer origin s)
    (parameters : BernsteinReplayParameters bits first η s)
    (inputAbove : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ saved.buffer.nr j)
    (packed : 3*s.nm 0 < 8*2^bits) (frame : SchedulerAdministrativeFrame s t),
    BernsteinReplayParameters bits first η t ∧ BernsteinRootBufferFrame saved.buffer origin t) ∧
  (∀ {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m bits lo hi slot allocation : ℕ}
    {φ η : ℝ} {G : Graph} {origin s t root : ArithmeticState} {first : Bool}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G origin root)
    (prior : BernsteinRootBufferFrame saved.buffer origin s)
    (parameters : BernsteinReplayParameters bits first η s)
    (inputAbove : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ saved.buffer.nr j)
    (inputBelow : ∀ j, 17 ≤ j → j ≤ 20 → saved.buffer.nr j+saved.buffer.nr (j+4) ≤ hi)
    (base : 18*2^bits ≤ hi) (packed : lo < 8*2^bits)
    (child : 2 ≤ slot) (fits : slot < 2^bits)
    (frame : SchedulerPrivateArrays lo hi slot s t allocation) (floor : t.nr 56 = s.nr 56),
    BernsteinReplayParameters bits first η t ∧ BernsteinRootBufferFrame saved.buffer origin t) ∧
  (∀ (step : InteractionState → InteractionState) (s : InteractionState) (ticks : ℕ)
    (check : ∀ i < ticks, ((step^[i]) s).machine.nr 59 ≤ ((step^[i+1]) s).machine.nr 59),
    ∀ lo hi, lo ≤ hi → hi ≤ ticks →
      ((step^[lo]) s).machine.nr 59 ≤ ((step^[hi]) s).machine.nr 59) ∧
  (∀ {β : PieceEdit → Prop} (pieces : List PieceBatch)
    (activate : ∀ key parents edges, .create key parents edges ∈ initialSamplerEdits pieces →
      β (.create key parents edges)),
    ∀ edit ∈ initialSamplerEdits pieces, β edit) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ)
    (regs : List (Bool × ℕ)) (ε η : ℝ) (B : ResourceBounds) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (pieces : List PieceBatch) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (origin : ArithmeticState)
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
    (rootFits : 1 < 2^bits)
    (decoded : decodeEdits rows.length rows = some (initialSamplerEdits pieces))
    (valid : applyPieceEdits [] (initialSamplerEdits pieces) =
      some (((initialSamplerEdits pieces).foldl advancePieceBatches []).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount (initialSamplerEdits pieces),fun _ => 0,[]⟩ (initialSamplerEdits pieces) s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (memory : BernsteinReplayMemory true limit origin s.machine)
    (allocation : s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ≤ limit)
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
    (arenaFloor : floor = 32*2^bits) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (arenaRegisters : ∀ q unread, Keep q unread → q.machine.nr 57 = 8*2^bits ∧ q.machine.nr 41 = 8*2^bits)
    (activateBirth : ∀ scan key parents edges rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan
        (.create key parents edges::rest) q),
      .create key parents edges ∈ initialSamplerEdits pieces →
      BernsteinReplayEdits scan (.create key parents edges::rest)
        ((initialSamplerEdits pieces).foldl advancePieceBatches []) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory true limit origin q.machine → Keep q unread → Observe q state.pieces unread →
      q.machine.nr 59+(.create key parents edges::rest).countP PieceEdit.creates ≤ limit →
      .remove key ∉ rest →
      ∀ records : ℕ,
      records+pieceEditRecords (.create key parents edges) ≤ frameRecordCount (initialSamplerEdits pieces) →
      q.machine.nr 58 ≤ s.machine.nr 58+4*records →
      ∃ ticks, let advanced := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
        ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan (.create key parents edges)) rest advanced.1,
          BernsteinSamplerArchive strength maxBirth slots B η next.pieces advanced.2 authority ∧
          BernsteinReplayMemory true limit origin advanced.1.machine ∧
          advanced.1.outputs = q.outputs ∧ advanced.1.G = q.G ∧ advanced.1.work = q.work+ticks ∧
          advanced.1.machine.nr 59 = q.machine.nr 59+1 ∧
          ticks ≤ activationRate*pieceEditRecords (.create key parents edges) ∧ Keep advanced.1 advanced.2 ∧
          advanced.1.machine.nr 58 ≤ s.machine.nr 58+4*(records+pieceEditRecords (.create key parents edges)) ∧
          Observe advanced.1 next.pieces advanced.2),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ finished : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          ⟨0,fun _ => 0,(initialSamplerEdits pieces).foldl advancePieceBatches []⟩ [] t.1,
        BernsteinSamplerArchive strength maxBirth slots B η finished.pieces t.2 authority ∧
        BernsteinReplayMemory true limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧ ∃ administrative active,
          t.1.work = s.work+administrative+active ∧
          administrative ≤ (28*bits+158)*(initialSamplerEdits pieces).length+
            (8*bits+75)*ready.pieces.retirementRows (initialSamplerEdits pieces)+(8*bits+25) ∧
          active ≤ activationRate*frameRecordCount (initialSamplerEdits pieces) ∧
          t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧ Observe t.1 finished.pieces t.2) ∧
  (∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits ticks : ℕ} {first : Bool} {ε φ η : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState} {ω : BucketTape}
    (before : Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      first ε φ η G S full origin root s unread)
    (packed : 3*s.machine.nm 0 < 8*2^bits),
    let step := onlineStep P n m 0 T ε G false S ω
    let next := step^[ticks] s
    next.history.2.2 = s.history.2.2 →
    SchedulerAdministrativeFrame s.machine next.machine →
    (∀ i < ticks, let q := step^[i] s
      q.machine.pc = pieceEntry → q.machine.nr 1 < next.machine.nr 59) →
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      first ε φ η G S full origin root next unread) ∧
  (∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits : ℕ} {first : Bool} {ε φ η : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState}
    (saved : Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      first ε φ η G S full origin root s unread),
    s.machine.nr 57 = 8*2^bits ∧ s.machine.nr 41 = 8*2^bits) ∧
  (∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits lower upper slot allocation : ℕ} {first : Bool} {ε φ η : ℝ}
    {G : Graph} {S : Strategy} {full unread after : Fin (slots+1) → BucketTape}
    {origin root : ArithmeticState} {s t : InteractionState} {time : ℕ}
    (before : BernsteinParkedReplay P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root time s unread)
    (reach : ∃ nextTime, BernsteinReplayReach P slots pieceEntry n m T ε G S full nextTime t after)
    (cutoff : upper = s.machine.nr 58) (packed : lower < 8*2^bits)
    (child : 2 ≤ slot) (fits : slot < 2^bits)
    (frame : SchedulerPrivateArrays lower upper slot s.machine t.machine allocation)
    (sameFloor : t.machine.nr 56 = s.machine.nr 56),
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root t after) ∧
  (∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits lower upper slot : ℕ} {first : Bool} {ε φ η : ℝ}
    {G : Graph} {S : Strategy} {full unread after : Fin (slots+1) → BucketTape}
    {origin root : ArithmeticState} {s t : InteractionState} {time : ℕ}
    (before : BernsteinParkedReplay P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root time s unread)
    (reach : ∃ nextTime, BernsteinReplayReach P slots pieceEntry n m T ε G S full nextTime t after)
    (below : ∀ j, 17 ≤ j → j ≤ 20 → before.saved.buffer.nr j+before.saved.buffer.nr (j+4) ≤ upper)
    (base : 18*2^bits ≤ upper) (packed : lower < 8*2^bits) (child : 2 ≤ slot) (fits : slot < 2^bits)
    (frame : SchedulerPrivateArrays lower upper slot s.machine t.machine)
    (sameFloor : t.machine.nr 56 = s.machine.nr 56),
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root t after) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {replayEntry pieceEntry childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G rows : Graph} {S : Strategy}
    {full tapes : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState} {arrival : ℕ} {pieces : List PieceBatch}
    (permanent : Fin (slots+1))
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (initialTime : BernsteinCheckpointTime P slots n m T ε G S full arrival (s,tapes))
    (initialEmpty : s.outputs = [])
    (inputValid : ValidGraph n s.G) (inputCapacity : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (related : List.Forall₂ SamplerMatchesPiece pieces
      ((initialSamplerEdits pieces).foldl advancePieceBatches []))
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels)
    (replayed :
      ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
        ∃ cursor : SchedulerPassInvariant regs replayEntry childPC bits 1 floor rows
            ⟨0,fun _ => 0,(initialSamplerEdits pieces).foldl advancePieceBatches []⟩ [] t.1,
          BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) cursor.pieces t.2 authority ∧
          BernsteinReplayMemory true limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
          t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
          Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
            true ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
          t.2 permanent = tapes permanent ∧
          ∃ admin active, t.1.work = s.work+admin+active ∧
            admin ≤ (28*bits+158)*(initialSamplerEdits pieces).length+(8*bits+25) ∧
            active ≤ activationRate*frameRecordCount (initialSamplerEdits pieces) ∧
            t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧ Observe t.1 cursor.pieces t.2),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ exit : BernsteinReplayExit replayEntry regs C φ ε A B bits floor slots n m maxBirth strength childPC t.1 t.2 authority,
        exit.root = root ∧ exit.pieces = pieces ∧ exit.samplers = (initialSamplerEdits pieces).foldl advancePieceBatches [] ∧
        BernsteinCheckpointTime P slots n m T ε G S full (ticks+arrival) t ∧ t.1.outputs = [] ∧
        t.1.G = s.G ∧ t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
        Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
          true ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
        t.2 permanent = tapes permanent ∧
        Observe t.1 exit.cursor.pieces t.2 ∧
        BernsteinReplayMemory true limit origin t.1.machine ∧
        t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧
        t.1.work ≤ s.work+(28*bits+158)*(initialSamplerEdits pieces).length+
          (8*bits+25)+activationRate*frameRecordCount (initialSamplerEdits pieces)) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {replayEntry pieceEntry childPC bits floor slots limit n m T strength maxBirth birthRate eraseRate : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G rows : Graph} {S : Strategy}
    {full tapes : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState} {arrival baseRecords baseWork inputBase scanBudget : ℕ}
    {pieces batches : List PieceBatch} {edits : List PieceEdit}
    (permanent : Fin (slots+1))
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (Lifetime : ∀ {children : List PieceBatch} {q : ArithmeticState},
      SchedulerLiveLedger regs children q → List ChildWorkAccount → Prop)
    (time : BernsteinCheckpointTime P slots n m T ε G S full arrival (s,tapes))
    (valid : ValidGraph n s.G) (cap : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (related : List.Forall₂ SamplerMatchesPiece pieces (edits.foldl advancePieceBatches batches))
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels)
    (replayed :
      ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
        ∃ cursor : SchedulerPassInvariant regs replayEntry childPC bits 1 floor rows
            ⟨0,fun _ => 0,edits.foldl advancePieceBatches batches⟩ [] t.1,
          BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) cursor.pieces t.2 authority ∧
          BernsteinReplayMemory false limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
          t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
          Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
            false ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
          t.2 permanent = tapes permanent ∧
          ∃ admin active, t.1.work = s.work+admin+active ∧
            admin ≤ scanBudget ∧
            (∃ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
              (frameRecordCount edits) active t.1.machine, Lifetime cursor.pieces account.charge.charge.accounts) ∧
            Observe t.1 cursor.pieces t.2),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ exit : BernsteinReplayExit replayEntry regs C φ ε A B bits floor slots n m maxBirth strength childPC t.1 t.2 authority,
        exit.root = root ∧ exit.pieces = pieces ∧
        BernsteinCheckpointTime P slots n m T ε G S full (ticks+arrival) t ∧
        t.1.outputs = s.outputs ∧ t.1.G = s.G ∧ t.1.machine.nr 63 = 2 ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
        Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
          false ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
        t.2 permanent = tapes permanent ∧
        BernsteinReplayMemory false limit origin t.1.machine ∧
        ∃ admin active, t.1.work = s.work+admin+active ∧
          admin ≤ scanBudget ∧
          (∃ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
            (frameRecordCount edits) active t.1.machine, Lifetime exit.cursor.pieces account.charge.charge.accounts) ∧
          Observe t.1 exit.cursor.pieces t.2) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P decomposer scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (rootEntry pieceEntry gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ)
    (ε C φ A : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (pieces : List PieceBatch) (s : InteractionState) (full tapes : Fin (slots+1) → BucketTape)
    (origin root : ArithmeticState) (arrival : ℕ)
    (permanent : Fin (slots+1))
    (layoutScan : P = scanPre++(schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core++scanPost)
    (layoutRetire : P = retirePre++schedulerRetireCode retirePre.length scanPre.length++retirePost)
    (layoutReplay : P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birth).map .core++replayPost)
    (scanAbove : pieceEntry+1 ≤ scanPre.length) (retireAbove : pieceEntry+1 ≤ retirePre.length)
    (replayAbove : pieceEntry+1 ≤ replayPre.length)
    («protected» : List ℕ)
    (protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length gate erase birth).length)
    (rootFits : 1 < 2^bits)
    (decoded : decodeEdits rows.length rows = some (initialSamplerEdits pieces))
    (valid : applyPieceEdits [] (initialSamplerEdits pieces) =
      some (((initialSamplerEdits pieces).foldl advancePieceBatches []).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount (initialSamplerEdits pieces),fun _ => 0,[]⟩ (initialSamplerEdits pieces) s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ready.pieces tapes authority)
    (memory : BernsteinReplayMemory true limit origin s.machine)
    (available : s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ≤ limit)
    (time : BernsteinCheckpointTime P slots n m T ε G S full arrival (s,tapes))
    (inputValid : ValidGraph n s.G) (inputCap : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (empty : s.outputs = [])
    (related : List.Forall₂ SamplerMatchesPiece pieces ((initialSamplerEdits pieces).foldl advancePieceBatches []))
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (noRetire : ready.pieces.retirementRows (initialSamplerEdits pieces) = 0)
    (arenaFloor : floor = 32*2^bits) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels)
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
        pieceEntry+1 ≤ pc ∧ pc ∉ «protected») →
      Observe t next unread),
    let η := ε*φ^5/(2*C^2)
    let Keep q view :=
      Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits true ε φ η G S full origin root q view ∧
      view permanent = tapes permanent
    Keep s tapes →
    (∀ scan key parents edges rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan
        (.create key parents edges::rest) q),
      .create key parents edges ∈ initialSamplerEdits pieces →
      BernsteinReplayEdits scan (.create key parents edges::rest)
        ((initialSamplerEdits pieces).foldl advancePieceBatches []) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory true limit origin q.machine → Keep q unread → Observe q state.pieces unread →
      q.machine.nr 59+(.create key parents edges::rest).countP PieceEdit.creates ≤ limit →
      .remove key ∉ rest →
      ∀ records : ℕ,
      records+pieceEditRecords (.create key parents edges) ≤ frameRecordCount (initialSamplerEdits pieces) →
      q.machine.nr 58 ≤ s.machine.nr 58+4*records →
      ∃ ticks, let advance := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
        ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan (.create key parents edges)) rest advance.1,
          BernsteinSamplerArchive strength maxBirth slots B η next.pieces advance.2 authority ∧
          BernsteinReplayMemory true limit origin advance.1.machine ∧
          advance.1.outputs = q.outputs ∧ advance.1.G = q.G ∧ advance.1.work = q.work+ticks ∧
          advance.1.machine.nr 59 = q.machine.nr 59+1 ∧
          ticks ≤ activationRate*pieceEditRecords (.create key parents edges) ∧ Keep advance.1 advance.2 ∧
          advance.1.machine.nr 58 ≤ s.machine.nr 58+4*(records+pieceEditRecords (.create key parents edges)) ∧
          Observe advance.1 next.pieces advance.2) →
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ exit : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC t.1 t.2 authority,
        exit.root = root ∧ exit.pieces = pieces ∧ exit.samplers = (initialSamplerEdits pieces).foldl advancePieceBatches [] ∧
        BernsteinCheckpointTime P slots n m T ε G S full (ticks+arrival) t ∧
        t.1.outputs = [] ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧
        Observe t.1 exit.cursor.pieces t.2 ∧
        BernsteinReplayMemory true limit origin t.1.machine ∧
        t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧
        t.1.work ≤ s.work+(28*bits+158)*(initialSamplerEdits pieces).length+
          (8*bits+25)+activationRate*frameRecordCount (initialSamplerEdits pieces)) ∧
  (∀ {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate adminRate birthRate eraseRate elapsed : ℕ}
    {ε C φ A : ℝ} {B samplerBounds : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {full tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {nativeFirst : Snapshot}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC s tapes authority)
    (memory : BernsteinReplayMemory true limit origin s.machine)
    (sourceYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (rootMatches : ready.root = root.machine) (graphMatches : root.G = s.G)
    (rootOutput : root.outputs = [nativeFirst]) (unit : UnweightedInput G) (empty : s.outputs = [])
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (rootFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (position : BernsteinCheckpointTime P slots n m T ε G S full elapsed (s,tapes))
    (budget : ((s.work+bernsteinReplayExitTicks s.machine+1 : ℕ) : ℝ) ≤ initBudget B n m ε),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = [frame] ∧ (frame.work : ℝ) ≤ initBudget B n m ε ∧
      BernsteinCheckpointTime P slots n m T ε G S full (ticks+elapsed+1) out ∧
      (∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth strength limit
        rootRate adminRate birthRate eraseRate G S strategy tape full frame frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = List.replicate (out.1.machine.nr 59-2) ⟨0,0,0,0⟩) ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine) :=
  ⟨@BernsteinRootBufferFrame.administrative,
    @BernsteinRootBufferFrame.sampler_replay,
    @BernsteinReplayRegisters.administrative,
    @BernsteinReplayRegisters.activation,
    @BernsteinReplayParameters.administrative,
    @BernsteinReplayParameters.activation,
    @BernsteinRootBuffers.keep_through_scan,
    @BernsteinRootBuffers.keep_through_sampler,
    @bernstein59_issued_slots_mono,
    @bernstein59_initial_activation,
    @bernstein59_execute_initial_frame,
    @Bernstein59ParkedAt.advance_admin,
    @Bernstein59ParkedAt.arena_registers,
    @Bernstein59ParkedAt.advance_child,
    @Bernstein59ParkedAt.advance_erase,
    @bernstein59_first_pass_exit,
    @bernstein59_later_pass_exit,
    @bernstein59_run_first_pass,
    @bernstein59_publish_first⟩
end

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open VehicleRoutingSurvey.Routing
open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch

theorem solution :
  ((∀ {decomposer : OnlineProgram} {entry other n m : ℕ} {regs : List (Bool × ℕ)}
    {φ : ℝ} {G : Graph} {s root : ArithmeticState}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G s root) (same : entry = other),
    (installedRootBuffer saved same).buffer = saved.buffer) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph}
    {strategy : Strategy} {tape : BucketTape} {parked : InteractionState}
    (source : BernsteinSourceYield P n m T φ G strategy tape parked),
    parked.machine.pc ≤ P.length) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph}
    {strategy : Strategy} {tape : BucketTape} {parked : InteractionState}
    (source : BernsteinSourceYield P n m T φ G strategy tape parked),
    childYieldCount parked.history = parked.outputs.length ∧
      ∀ i < parked.history.2.2.length, tape i = replayTape parked.history i) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph}
    {strategy : Strategy} {tape : BucketTape} {parked : InteractionState}
    (source : BernsteinSourceYield P n m T φ G strategy tape parked)
    (frame : Snapshot) (member : frame ∈ parked.outputs),
    frame.work ≤ parked.work) ∧
  (∀ {P pre post : OnlineProgram} {finish erase birth childPC bits floor n m T key : ℕ}
    {ε : ℝ} {G rows edges : Graph} {parents : List ℕ} {rest : List PieceEdit}
    {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre++(schedulerFrameReplayCode pre.length finish erase birth).map .core++post)
    (ready : SchedulerFrameCursor pre.length childPC bits 1 floor rows (.create key parents edges::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (room : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[4*bits+48] s).machine) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t buffer : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    (floorAt : floor = 32*2^bits) (width : s.nr 2 = bits)
    (offset : s.nr 56 = floor) (descriptorBase : s.nr 57 = 8*2^bits)
    (packed : 3*s.nm 0 < 8*2^bits) (rootAbove : 18*2^bits ≤ buffer.nr 17)
    (frame : SchedulerAdministrativeFrame s t)
    (geometry : BernsteinSamplerGeometry child entry bits floor limit maxBirth η old)
    (arena : Nonempty (BernsteinSamplerArena floor buffer old))
    (survives : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key),
    BernsteinSamplerGeometry child entry bits floor limit maxBirth η next ∧
      Nonempty (BernsteinSamplerArena floor buffer next)) ∧
  (∀ {P lead tail child : OnlineProgram} {slots callback mount entry selected ticks n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (layout : P = compiledSchedulerChild lead callback child tail) (entryAt : lead.length = entry)
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1)
      mount callback entry (schedulerChildEntry entry child child.length) selected ticks)
    (mounted : ((bernsteinRoutedStep slots P n m T ε G S)^[mount] start).1.machine.nr 1 = selected),
    ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1.machine.nr 1 = selected) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth base endAt key : ℕ}
    {η : ℝ} {parents : List ℕ} {edges : Graph} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s : ArithmeticState} {ledger : SchedulerLiveLedger regs batches s}
    (receipt : SchedulerParkedBirthInput child entry base endAt η parents edges
      (ledger.paused key) (ledger.buffers key))
    (baseFits : 18*2^bits ≤ base) (room : endAt ≤ floor) (allocated : endAt ≤ s.nr 58),
    BernsteinSamplerInput child entry bits floor limit maxBirth η ledger
      (initialPieceBatch (newPiece key parents edges))) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth allocation : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t rootBuffer : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (arena : BernsteinSamplerArena floor rootBuffer old)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key) (paused : next.paused b.start.key = old.paused b.start.key)
    (width : s.nr 2 = bits) (descriptor : s.nr 57 = 8*2^bits) (sameFloor : t.nr 56 = s.nr 56)
    (fits : s.nr 59 < 2^bits) (space : s.nr 58 ≤ s.nr 56) (base : 18*2^bits ≤ s.nr 58)
    (rootAbove : 18*2^bits ≤ rootBuffer.nr 17) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (frame : SchedulerPrivateArrays (3*(limit*maxBirth+1)) (s.nr 58) (s.nr 59) s t allocation),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b ∧
      ∀ j, 17 ≤ j → j ≤ 24 → (next.buffers b.start.key).nr j = (old.buffers b.start.key).nr j)) ∧
  ((∀ {buffer s t : ArithmeticState}
    (frame : SchedulerAdministrativeFrame s t)
    (descriptorAbove : 3*s.nm 0 < metadataHead (atContext s 1))
    (descriptorBelow : metadataHead (atContext s 1)+9 ≤ s.nr 56)
    (inputAbove : ∀ j, 17 ≤ j → j ≤ 20 → 3*s.nm 0 < buffer.nr j)
    (inputBelow : ∀ j, 17 ≤ j → j ≤ 20 → buffer.nr j+buffer.nr (j+4) ≤ s.nr 56),
    BernsteinRootBufferFrame buffer s t) ∧
  (∀ {buffer s t : ArithmeticState} {bits lo hi slot allocation : ℕ}
    (frame : SchedulerPrivateArrays lo hi slot s t allocation) (floor : t.nr 56 = s.nr 56)
    (offset : s.nr 56 = 32*2^bits) (metadata : s.nr 57 = 8*2^bits)
    (packed : lo < 8*2^bits) (sampler : 2 ≤ slot) (slotFits : slot < 2^bits)
    (high : 18*2^bits ≤ hi)
    (rootInput : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ buffer.nr j)
    (rootEnd : ∀ j, 17 ≤ j → j ≤ 20 → buffer.nr j+buffer.nr (j+4) ≤ min hi (s.nr 56)),
    BernsteinRootBufferFrame buffer s t) ∧
  (∀ {bits : ℕ} {first : Bool} {s t : ArithmeticState}
    (prior : BernsteinReplayRegisters bits first s) (frame : SchedulerAdministrativeFrame s t),
    BernsteinReplayRegisters bits first t) ∧
  (∀ {bits lo hi slot allocation : ℕ} {first : Bool} {s t : ArithmeticState}
    (prior : BernsteinReplayRegisters bits first s) (frame : SchedulerPrivateArrays lo hi slot s t allocation)
    (offset : t.nr 56 = s.nr 56),
    BernsteinReplayRegisters bits first t) ∧
  (∀ {bits : ℕ} {first : Bool} {η : ℝ} {s t : ArithmeticState}
    (prior : BernsteinReplayParameters bits first η s) (packed : 3*s.nm 0 < 8*2^bits)
    (frame : SchedulerAdministrativeFrame s t),
    BernsteinReplayParameters bits first η t) ∧
  (∀ {bits lo hi slot allocation : ℕ} {first : Bool} {η : ℝ} {s t : ArithmeticState}
    (prior : BernsteinReplayParameters bits first η s) (packed : lo < 8*2^bits)
    (input : 18*2^bits ≤ hi) (selected : 2 ≤ slot)
    (frame : SchedulerPrivateArrays lo hi slot s t allocation) (floor : t.nr 56 = s.nr 56),
    BernsteinReplayParameters bits first η t) ∧
  (∀ {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m bits : ℕ}
    {φ η : ℝ} {G : Graph} {origin s t root : ArithmeticState} {first : Bool}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G origin root)
    (prior : BernsteinRootBufferFrame saved.buffer origin s)
    (parameters : BernsteinReplayParameters bits first η s)
    (inputAbove : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ saved.buffer.nr j)
    (packed : 3*s.nm 0 < 8*2^bits) (frame : SchedulerAdministrativeFrame s t),
    BernsteinReplayParameters bits first η t ∧ BernsteinRootBufferFrame saved.buffer origin t) ∧
  (∀ {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m bits lo hi slot allocation : ℕ}
    {φ η : ℝ} {G : Graph} {origin s t root : ArithmeticState} {first : Bool}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G origin root)
    (prior : BernsteinRootBufferFrame saved.buffer origin s)
    (parameters : BernsteinReplayParameters bits first η s)
    (inputAbove : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ saved.buffer.nr j)
    (inputBelow : ∀ j, 17 ≤ j → j ≤ 20 → saved.buffer.nr j+saved.buffer.nr (j+4) ≤ hi)
    (base : 18*2^bits ≤ hi) (packed : lo < 8*2^bits)
    (child : 2 ≤ slot) (fits : slot < 2^bits)
    (frame : SchedulerPrivateArrays lo hi slot s t allocation) (floor : t.nr 56 = s.nr 56),
    BernsteinReplayParameters bits first η t ∧ BernsteinRootBufferFrame saved.buffer origin t) ∧
  (∀ (step : InteractionState → InteractionState) (s : InteractionState) (ticks : ℕ)
    (check : ∀ i < ticks, ((step^[i]) s).machine.nr 59 ≤ ((step^[i+1]) s).machine.nr 59),
    ∀ lo hi, lo ≤ hi → hi ≤ ticks →
      ((step^[lo]) s).machine.nr 59 ≤ ((step^[hi]) s).machine.nr 59) ∧
  (∀ {β : PieceEdit → Prop} (pieces : List PieceBatch)
    (activate : ∀ key parents edges, .create key parents edges ∈ initialSamplerEdits pieces →
      β (.create key parents edges)),
    ∀ edit ∈ initialSamplerEdits pieces, β edit) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ)
    (regs : List (Bool × ℕ)) (ε η : ℝ) (B : ResourceBounds) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (pieces : List PieceBatch) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (origin : ArithmeticState)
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
    (rootFits : 1 < 2^bits)
    (decoded : decodeEdits rows.length rows = some (initialSamplerEdits pieces))
    (valid : applyPieceEdits [] (initialSamplerEdits pieces) =
      some (((initialSamplerEdits pieces).foldl advancePieceBatches []).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount (initialSamplerEdits pieces),fun _ => 0,[]⟩ (initialSamplerEdits pieces) s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (memory : BernsteinReplayMemory true limit origin s.machine)
    (allocation : s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ≤ limit)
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
    (arenaFloor : floor = 32*2^bits) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (arenaRegisters : ∀ q unread, Keep q unread → q.machine.nr 57 = 8*2^bits ∧ q.machine.nr 41 = 8*2^bits)
    (activateBirth : ∀ scan key parents edges rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan
        (.create key parents edges::rest) q),
      .create key parents edges ∈ initialSamplerEdits pieces →
      BernsteinReplayEdits scan (.create key parents edges::rest)
        ((initialSamplerEdits pieces).foldl advancePieceBatches []) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory true limit origin q.machine → Keep q unread → Observe q state.pieces unread →
      q.machine.nr 59+(.create key parents edges::rest).countP PieceEdit.creates ≤ limit →
      .remove key ∉ rest →
      ∀ records : ℕ,
      records+pieceEditRecords (.create key parents edges) ≤ frameRecordCount (initialSamplerEdits pieces) →
      q.machine.nr 58 ≤ s.machine.nr 58+4*records →
      ∃ ticks, let advanced := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
        ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan (.create key parents edges)) rest advanced.1,
          BernsteinSamplerArchive strength maxBirth slots B η next.pieces advanced.2 authority ∧
          BernsteinReplayMemory true limit origin advanced.1.machine ∧
          advanced.1.outputs = q.outputs ∧ advanced.1.G = q.G ∧ advanced.1.work = q.work+ticks ∧
          advanced.1.machine.nr 59 = q.machine.nr 59+1 ∧
          ticks ≤ activationRate*pieceEditRecords (.create key parents edges) ∧ Keep advanced.1 advanced.2 ∧
          advanced.1.machine.nr 58 ≤ s.machine.nr 58+4*(records+pieceEditRecords (.create key parents edges)) ∧
          Observe advanced.1 next.pieces advanced.2),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ finished : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          ⟨0,fun _ => 0,(initialSamplerEdits pieces).foldl advancePieceBatches []⟩ [] t.1,
        BernsteinSamplerArchive strength maxBirth slots B η finished.pieces t.2 authority ∧
        BernsteinReplayMemory true limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧ ∃ administrative active,
          t.1.work = s.work+administrative+active ∧
          administrative ≤ (28*bits+158)*(initialSamplerEdits pieces).length+
            (8*bits+75)*ready.pieces.retirementRows (initialSamplerEdits pieces)+(8*bits+25) ∧
          active ≤ activationRate*frameRecordCount (initialSamplerEdits pieces) ∧
          t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧ Observe t.1 finished.pieces t.2) ∧
  (∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits ticks : ℕ} {first : Bool} {ε φ η : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState} {ω : BucketTape}
    (before : Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      first ε φ η G S full origin root s unread)
    (packed : 3*s.machine.nm 0 < 8*2^bits),
    let step := onlineStep P n m 0 T ε G false S ω
    let next := step^[ticks] s
    next.history.2.2 = s.history.2.2 →
    SchedulerAdministrativeFrame s.machine next.machine →
    (∀ i < ticks, let q := step^[i] s
      q.machine.pc = pieceEntry → q.machine.nr 1 < next.machine.nr 59) →
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      first ε φ η G S full origin root next unread) ∧
  (∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits : ℕ} {first : Bool} {ε φ η : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState}
    (saved : Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      first ε φ η G S full origin root s unread),
    s.machine.nr 57 = 8*2^bits ∧ s.machine.nr 41 = 8*2^bits) ∧
  (∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits lower upper slot allocation : ℕ} {first : Bool} {ε φ η : ℝ}
    {G : Graph} {S : Strategy} {full unread after : Fin (slots+1) → BucketTape}
    {origin root : ArithmeticState} {s t : InteractionState} {time : ℕ}
    (before : BernsteinParkedReplay P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root time s unread)
    (reach : ∃ nextTime, BernsteinReplayReach P slots pieceEntry n m T ε G S full nextTime t after)
    (cutoff : upper = s.machine.nr 58) (packed : lower < 8*2^bits)
    (child : 2 ≤ slot) (fits : slot < 2^bits)
    (frame : SchedulerPrivateArrays lower upper slot s.machine t.machine allocation)
    (sameFloor : t.machine.nr 56 = s.machine.nr 56),
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root t after) ∧
  (∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits lower upper slot : ℕ} {first : Bool} {ε φ η : ℝ}
    {G : Graph} {S : Strategy} {full unread after : Fin (slots+1) → BucketTape}
    {origin root : ArithmeticState} {s t : InteractionState} {time : ℕ}
    (before : BernsteinParkedReplay P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root time s unread)
    (reach : ∃ nextTime, BernsteinReplayReach P slots pieceEntry n m T ε G S full nextTime t after)
    (below : ∀ j, 17 ≤ j → j ≤ 20 → before.saved.buffer.nr j+before.saved.buffer.nr (j+4) ≤ upper)
    (base : 18*2^bits ≤ upper) (packed : lower < 8*2^bits) (child : 2 ≤ slot) (fits : slot < 2^bits)
    (frame : SchedulerPrivateArrays lower upper slot s.machine t.machine)
    (sameFloor : t.machine.nr 56 = s.machine.nr 56),
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root t after) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {replayEntry pieceEntry childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G rows : Graph} {S : Strategy}
    {full tapes : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState} {arrival : ℕ} {pieces : List PieceBatch}
    (permanent : Fin (slots+1))
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (initialTime : BernsteinCheckpointTime P slots n m T ε G S full arrival (s,tapes))
    (initialEmpty : s.outputs = [])
    (inputValid : ValidGraph n s.G) (inputCapacity : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (related : List.Forall₂ SamplerMatchesPiece pieces
      ((initialSamplerEdits pieces).foldl advancePieceBatches []))
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels)
    (replayed :
      ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
        ∃ cursor : SchedulerPassInvariant regs replayEntry childPC bits 1 floor rows
            ⟨0,fun _ => 0,(initialSamplerEdits pieces).foldl advancePieceBatches []⟩ [] t.1,
          BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) cursor.pieces t.2 authority ∧
          BernsteinReplayMemory true limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
          t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
          Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
            true ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
          t.2 permanent = tapes permanent ∧
          ∃ admin active, t.1.work = s.work+admin+active ∧
            admin ≤ (28*bits+158)*(initialSamplerEdits pieces).length+(8*bits+25) ∧
            active ≤ activationRate*frameRecordCount (initialSamplerEdits pieces) ∧
            t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧ Observe t.1 cursor.pieces t.2),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ exit : BernsteinReplayExit replayEntry regs C φ ε A B bits floor slots n m maxBirth strength childPC t.1 t.2 authority,
        exit.root = root ∧ exit.pieces = pieces ∧ exit.samplers = (initialSamplerEdits pieces).foldl advancePieceBatches [] ∧
        BernsteinCheckpointTime P slots n m T ε G S full (ticks+arrival) t ∧ t.1.outputs = [] ∧
        t.1.G = s.G ∧ t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
        Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
          true ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
        t.2 permanent = tapes permanent ∧
        Observe t.1 exit.cursor.pieces t.2 ∧
        BernsteinReplayMemory true limit origin t.1.machine ∧
        t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧
        t.1.work ≤ s.work+(28*bits+158)*(initialSamplerEdits pieces).length+
          (8*bits+25)+activationRate*frameRecordCount (initialSamplerEdits pieces)) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {replayEntry pieceEntry childPC bits floor slots limit n m T strength maxBirth birthRate eraseRate : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G rows : Graph} {S : Strategy}
    {full tapes : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState} {arrival baseRecords baseWork inputBase scanBudget : ℕ}
    {pieces batches : List PieceBatch} {edits : List PieceEdit}
    (permanent : Fin (slots+1))
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (Lifetime : ∀ {children : List PieceBatch} {q : ArithmeticState},
      SchedulerLiveLedger regs children q → List ChildWorkAccount → Prop)
    (time : BernsteinCheckpointTime P slots n m T ε G S full arrival (s,tapes))
    (valid : ValidGraph n s.G) (cap : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (related : List.Forall₂ SamplerMatchesPiece pieces (edits.foldl advancePieceBatches batches))
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels)
    (replayed :
      ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
        ∃ cursor : SchedulerPassInvariant regs replayEntry childPC bits 1 floor rows
            ⟨0,fun _ => 0,edits.foldl advancePieceBatches batches⟩ [] t.1,
          BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) cursor.pieces t.2 authority ∧
          BernsteinReplayMemory false limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
          t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
          Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
            false ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
          t.2 permanent = tapes permanent ∧
          ∃ admin active, t.1.work = s.work+admin+active ∧
            admin ≤ scanBudget ∧
            (∃ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
              (frameRecordCount edits) active t.1.machine, Lifetime cursor.pieces account.charge.charge.accounts) ∧
            Observe t.1 cursor.pieces t.2),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ exit : BernsteinReplayExit replayEntry regs C φ ε A B bits floor slots n m maxBirth strength childPC t.1 t.2 authority,
        exit.root = root ∧ exit.pieces = pieces ∧
        BernsteinCheckpointTime P slots n m T ε G S full (ticks+arrival) t ∧
        t.1.outputs = s.outputs ∧ t.1.G = s.G ∧ t.1.machine.nr 63 = 2 ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
        Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
          false ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
        t.2 permanent = tapes permanent ∧
        BernsteinReplayMemory false limit origin t.1.machine ∧
        ∃ admin active, t.1.work = s.work+admin+active ∧
          admin ≤ scanBudget ∧
          (∃ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
            (frameRecordCount edits) active t.1.machine, Lifetime exit.cursor.pieces account.charge.charge.accounts) ∧
          Observe t.1 exit.cursor.pieces t.2) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P decomposer scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (rootEntry pieceEntry gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ)
    (ε C φ A : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (pieces : List PieceBatch) (s : InteractionState) (full tapes : Fin (slots+1) → BucketTape)
    (origin root : ArithmeticState) (arrival : ℕ)
    (permanent : Fin (slots+1))
    (layoutScan : P = scanPre++(schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core++scanPost)
    (layoutRetire : P = retirePre++schedulerRetireCode retirePre.length scanPre.length++retirePost)
    (layoutReplay : P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birth).map .core++replayPost)
    (scanAbove : pieceEntry+1 ≤ scanPre.length) (retireAbove : pieceEntry+1 ≤ retirePre.length)
    (replayAbove : pieceEntry+1 ≤ replayPre.length)
    («protected» : List ℕ)
    (protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length gate erase birth).length)
    (rootFits : 1 < 2^bits)
    (decoded : decodeEdits rows.length rows = some (initialSamplerEdits pieces))
    (valid : applyPieceEdits [] (initialSamplerEdits pieces) =
      some (((initialSamplerEdits pieces).foldl advancePieceBatches []).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount (initialSamplerEdits pieces),fun _ => 0,[]⟩ (initialSamplerEdits pieces) s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ready.pieces tapes authority)
    (memory : BernsteinReplayMemory true limit origin s.machine)
    (available : s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ≤ limit)
    (time : BernsteinCheckpointTime P slots n m T ε G S full arrival (s,tapes))
    (inputValid : ValidGraph n s.G) (inputCap : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (empty : s.outputs = [])
    (related : List.Forall₂ SamplerMatchesPiece pieces ((initialSamplerEdits pieces).foldl advancePieceBatches []))
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (noRetire : ready.pieces.retirementRows (initialSamplerEdits pieces) = 0)
    (arenaFloor : floor = 32*2^bits) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels)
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
        pieceEntry+1 ≤ pc ∧ pc ∉ «protected») →
      Observe t next unread),
    let η := ε*φ^5/(2*C^2)
    let Keep q view :=
      Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits true ε φ η G S full origin root q view ∧
      view permanent = tapes permanent
    Keep s tapes →
    (∀ scan key parents edges rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan
        (.create key parents edges::rest) q),
      .create key parents edges ∈ initialSamplerEdits pieces →
      BernsteinReplayEdits scan (.create key parents edges::rest)
        ((initialSamplerEdits pieces).foldl advancePieceBatches []) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory true limit origin q.machine → Keep q unread → Observe q state.pieces unread →
      q.machine.nr 59+(.create key parents edges::rest).countP PieceEdit.creates ≤ limit →
      .remove key ∉ rest →
      ∀ records : ℕ,
      records+pieceEditRecords (.create key parents edges) ≤ frameRecordCount (initialSamplerEdits pieces) →
      q.machine.nr 58 ≤ s.machine.nr 58+4*records →
      ∃ ticks, let advance := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
        ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan (.create key parents edges)) rest advance.1,
          BernsteinSamplerArchive strength maxBirth slots B η next.pieces advance.2 authority ∧
          BernsteinReplayMemory true limit origin advance.1.machine ∧
          advance.1.outputs = q.outputs ∧ advance.1.G = q.G ∧ advance.1.work = q.work+ticks ∧
          advance.1.machine.nr 59 = q.machine.nr 59+1 ∧
          ticks ≤ activationRate*pieceEditRecords (.create key parents edges) ∧ Keep advance.1 advance.2 ∧
          advance.1.machine.nr 58 ≤ s.machine.nr 58+4*(records+pieceEditRecords (.create key parents edges)) ∧
          Observe advance.1 next.pieces advance.2) →
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ exit : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC t.1 t.2 authority,
        exit.root = root ∧ exit.pieces = pieces ∧ exit.samplers = (initialSamplerEdits pieces).foldl advancePieceBatches [] ∧
        BernsteinCheckpointTime P slots n m T ε G S full (ticks+arrival) t ∧
        t.1.outputs = [] ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧
        Observe t.1 exit.cursor.pieces t.2 ∧
        BernsteinReplayMemory true limit origin t.1.machine ∧
        t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧
        t.1.work ≤ s.work+(28*bits+158)*(initialSamplerEdits pieces).length+
          (8*bits+25)+activationRate*frameRecordCount (initialSamplerEdits pieces)) ∧
  (∀ {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate adminRate birthRate eraseRate elapsed : ℕ}
    {ε C φ A : ℝ} {B samplerBounds : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {full tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {nativeFirst : Snapshot}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC s tapes authority)
    (memory : BernsteinReplayMemory true limit origin s.machine)
    (sourceYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (rootMatches : ready.root = root.machine) (graphMatches : root.G = s.G)
    (rootOutput : root.outputs = [nativeFirst]) (unit : UnweightedInput G) (empty : s.outputs = [])
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (rootFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (position : BernsteinCheckpointTime P slots n m T ε G S full elapsed (s,tapes))
    (budget : ((s.work+bernsteinReplayExitTicks s.machine+1 : ℕ) : ℝ) ≤ initBudget B n m ε),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = [frame] ∧ (frame.work : ℝ) ≤ initBudget B n m ε ∧
      BernsteinCheckpointTime P slots n m T ε G S full (ticks+elapsed+1) out ∧
      (∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth strength limit
        rootRate adminRate birthRate eraseRate G S strategy tape full frame frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = List.replicate (out.1.machine.nr 59-2) ⟨0,0,0,0⟩) ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine)) :=
  ⟨@AdaptiveRefresh.Main.Reduction.scheduler_runtime_helper_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_runtime_first_pass_specifications⟩

#print axioms solution
