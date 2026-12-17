-- Prove2me | Definitions.hex_20.hex_ec.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsCore
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsCore
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-17T01:09:19.534087+00:00
-- url     : https://prove2.me/theorems/20ecc49d-12e7-52dc-8283-d5b49563f5cc
-- title:
--   Mounted child commit and activation certificates
-- statement:
--   Record the state and checked propositions used in the mounted edit replay.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_a3.hex_4c.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedCommitPrefix

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.defProp false
open VehicleRoutingSurvey.Routing
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private readIndexedRow from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private ledgerEraseRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
open private ledgerInsertRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
open private encodeLoggedStore from Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog
open private naturalDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open AdaptiveRefresh.Main.RAMImplementation
open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private relocateKernel from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private wasRemoved from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

namespace AdaptiveRefresh.Main.Reduction

private abbrev scheduler_child_commit_proposition_7 : Prop :=
  (∀ {slots rowCap ctx : ℕ} {s t q : ArithmeticState}
    {regs : List (Bool × ℕ)} (frame : SchedulerPrivateCommitFrame slots rowCap s t)
    (child : StoredChild regs (atContext s ctx) q) (fit : ctx < 2^s.nr 2) (positive : 0 < ctx) (other : ctx ≠ s.nr 1),
    StoredChild regs (atContext t ctx) q)

private abbrev scheduler_child_commit_proposition_8 : Prop :=
  (∀ {slots rowCap ctx : ℕ} {s t : ArithmeticState}
    (frame : SchedulerPrivateCommitFrame slots rowCap s t) (other : ctx ≠ s.nr 1)
    (above : 3*(slots*rowCap+1) < metadataHead (atContext s ctx)) (below : metadataHead (atContext s ctx)+9 ≤ s.nr 56)
    (j : Fin 9),
    t.nm (metadataHead (atContext t ctx)+j.val) = s.nm (metadataHead (atContext s ctx)+j.val))

private abbrev scheduler_child_commit_proposition_9 : Prop :=
  (∀ (lead tail child parkPre parkPost : OnlineProgram) (regs : List (Bool × ℕ))
    (callback dispatch slots ledgerSlots rowCap n m T cT : ℕ) (ε η : ℝ) (G initial : Graph)
    (S virtualStrategy : Strategy) (ω virtualTape : BucketTape) (s ch : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (row : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (parents : List ℕ)
    (layout : compiledSchedulerChild lead callback child tail = parkPre ++
      (schedulerParkCode parkPre.length regs).map .core ++
      (schedulerReconcileCode (parkPre.length+14*regs.length+24) dispatch).map .core ++ parkPost)
    (callbackAddress : parkPre.length = callback)
    (pc : s.machine.pc = schedulerChildEntry lead.length child ch.machine.pc)
    (view : ch.machine = activeChildState s.machine ch.machine.pc)
    (input : ChildInputArrays s.machine parents.length initial.length η initial ch.message)
    (log : ChildLogConfigured s.machine) (running : s.done = false)
    (stream : tapes (schedulerActiveSlot slots s) = fun i => virtualTape (ch.history.2.2.length+i))
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape)^[i] ch).outputs.length)
    (check : ∀ ticks, let v := (onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape)^[ticks] ch
      v.done = false → v.machine.halted = false → child[v.machine.pc]? = some .yield →
      v.outputs = ch.outputs → (readOutput v.machine).length ≤ rowCap ∧
        RegistersSupported regs (pausedYield child parents.length initial.length 0 cT η initial true virtualTape v).machine ∧
        ∀ i (hi : i < (readOutput v.machine).length), let e := (readOutput v.machine)[i]'hi
          e.u < parents.length ∧ e.v < parents.length)
    (book : SchedulerLedgerContents s.machine row nodes)
    (past : row (s.machine.nr 1) = fun i => (readOutput ch.machine)[i]?.bind (projectLedgerEdge parents))
    (oldHeight : s.machine.nr 37 = ch.machine.nm 0) (oldCap : ch.machine.nm 0 ≤ rowCap)
    (logBase : s.machine.nr 40 = s.machine.nr 38) (capBits : rowCap ≤ 2^s.machine.nr 2)
    (slot : 2 ≤ s.machine.nr 1 ∧ s.machine.nr 1 < s.machine.nr 59)
    (bits : s.machine.nr 59 ≤ 2^s.machine.nr 2) (slotsFit : s.machine.nr 1 < ledgerSlots)
    (uniform : ∀ ctx i, (row ctx i).isSome = true → ctx < ledgerSlots ∧ i < rowCap)
    (childStride : s.machine.nr 61 = 2*2^s.machine.nr 2)
    (labels : ChildArray s.machine.nm (s.machine.nr 19+4) parents.length parents)
    (arrayRoom : s.machine.nr 19+4+parents.length ≤ s.machine.nr 56)
    (arrayAvoid : s.machine.nr 19+4+parents.length ≤ metadataHead s.machine ∨
      metadataHead s.machine+9 ≤ s.machine.nr 19+4)
    (metadataRoom : metadataHead s.machine+9 ≤ s.machine.nr 56)
    (separated : 3*(ledgerSlots*rowCap+1) < s.machine.nr 19+4)
    (metadataOutput : 3*(ledgerSlots*rowCap+1) < metadataHead s.machine),
    let P := compiledSchedulerChild lead callback child tail
    let advance z x := onlineStep P n m 0 T ε G false S (fun _ => x) z
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun z => popActivationTape (schedulerActiveSlot slots z))
    ∃ (k ticks : ℕ) (stores : List (Bool × ℕ)) (afterNodes : ℕ → List ℕ),
      let v := (onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape)^[k] ch
      let paused := pausedYield child parents.length initial.length 0 cT η initial true virtualTape v
      let t := (routed^[ticks] (s,tapes)).1
      let gap := max (ch.machine.nm 0) (v.machine.nm 0)-min (ch.machine.nm 0) (v.machine.nm 0)
      let r := 28*s.machine.nr 2+197
      let b := 1+(s.machine.nr 2+4)*(11+4*(s.machine.nr 2+4))
      ticks ≤ (k*(4*s.machine.nr 2+18)+2)+(regs.length*(4*s.machine.nr 2+11)+24)+
        (12*s.machine.nr 2+46+gap*(3+r)+stores.length*(23+2*b+r)) ∧
      stores.length ≤ k ∧ t.machine.pc = dispatch ∧ t.machine.halted = false ∧ t.done = false ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 12 = s.machine.nr 61 ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧ v.outputs = ch.outputs ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput paused.machine,v.work+1⟩] ∧
      paused.G = ch.G ∧
      StoredChild regs (atContext t.machine (s.machine.nr 1)) paused.machine ∧
      SchedulerLedgerContents t.machine
        (Function.update row (s.machine.nr 1) (fun i => (readOutput paused.machine)[i]?.bind (projectLedgerEdge parents))) afterNodes ∧
      (∀ j : Fin 9, t.machine.nm (metadataHead s.machine+j.val) =
        if j.val = 8 then schedulerChildEntry lead.length child (v.machine.pc+1)
        else s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
      SchedulerPrivateCommitFrame ledgerSlots rowCap s.machine t.machine ∧
      (routed^[ticks] (s,tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots s) (fun i => virtualTape (v.history.2.2.length+i)) ∧
      (∀ full seen, unreadActivationTapes full seen = tapes →
        let slot := schedulerActiveSlot slots s
        let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
        counter^[ticks] (s,seen) = (t,Function.update seen slot
          (seen slot+(v.history.2.2.length-ch.history.2.2.length)))) ∧
      (∃ visit ≤ ticks,
        let atCallback := ((routed^[visit]) (s,tapes)).1
        atCallback.machine.pc = callback ∧ atCallback.machine.nr 1 = s.machine.nr 1 ∧
        (∀ i < visit, let q := ((routed^[i]) (s,tapes)).1
          lead.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry lead.length child child.length) ∧
        (∀ i : ℕ, visit ≤ i → i < ticks → let q := ((routed^[i]) (s,tapes)).1
          callback ≤ q.machine.pc ∧ q.machine.pc < schedulerCallbackEnd parkPre.length dispatch regs ∧
          q ∉ schedulerDrawStates P ∧
          (callback < t.machine.pc → visit < i → callback < q.machine.pc))))

abbrev scheduler_child_commit_proposition : Prop :=
  scheduler_child_commit_proposition_1 ∧ scheduler_child_commit_proposition_2 ∧ scheduler_child_commit_proposition_3 ∧ scheduler_child_commit_proposition_4 ∧ scheduler_child_commit_proposition_5 ∧ scheduler_child_commit_proposition_6 ∧ scheduler_child_commit_proposition_7 ∧ scheduler_child_commit_proposition_8 ∧ scheduler_child_commit_proposition_9

private abbrev scheduler_sampler_activation_proposition_1 : Prop :=
  (∀ (strength n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (B : ResourceBounds) (accuracy : Graph → Graph → Prop)
    (success : Successful (sampledRefreshProgram strength) B n m 0 T η G true S accuracy ω)
    (start : ℕ) (ch : InteractionState)
    (state : ch = supplyRealParameter 2000 (10000*strength : ℕ)
      (supplyRealParameter 2001 0 (interaction (sampledRefreshProgram strength) n m 0 T η G true S ω start)))
    (running : ch.done = false),
    ∃ k, ch.outputs.length <
      ((onlineStep (configurableAdditiveProgram 2000 2001) n m 0 T η G true S ω)^[k] ch).outputs.length)

private abbrev scheduler_sampler_activation_proposition_2 : Prop :=
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {s : ArithmeticState} (ledger : SchedulerLiveLedger regs batches s) (b : PieceBatch) (member : b ∈ batches)
    (id : ℕ) (present : ∃ e ∈ b.checkpoint.live, e.id = id)
    (time : (ledger.paused b.start.key).outputs.length ≤ b.start.live.length),
    let resumed := resumeYield b.start.parent.length b.start.live.length 0 b.start.live.length true
      (ledger.paused b.start.key) ([1,id],[])
    resumed.G = (eraseFromPiece b.checkpoint id).live ∧ resumed.done = false ∧ resumed.message = ([1,id],[]) ∧
      resumed.outputs = (ledger.paused b.start.key).outputs ∧ resumed.machine = (ledger.paused b.start.key).machine)

private abbrev scheduler_sampler_activation_proposition_3 : Prop :=
  (∀ (strength rowCap : ℕ) (η : ℝ) (b : PieceBatch)
    (S : Strategy) (ω : BucketTape) (B : ResourceBounds) (start : ℕ) (ch : InteractionState)
    (regs : List (Bool × ℕ))
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (supported : RegistersSupported regs ch.machine) (running : ch.done = false)
    (born : b.start.live = b.checkpoint.birth) (labels : b.start.parent = b.checkpoint.parent)
    (liveNow : ch.G = b.checkpoint.live) (fits : b.start.live.length ≤ rowCap)
    (mounted : ch = supplyRealParameter 2000 (10000*strength : ℕ) (supplyRealParameter 2001 0
      (interaction (sampledRefreshProgram strength) b.start.parent.length b.start.live.length 0 b.start.live.length
        η b.start.live true S ω start)))
    (success : Successful (sampledRefreshProgram strength) B b.start.parent.length b.start.live.length 0
      b.start.live.length η b.start.live true S
      (fun live H => opNorm (laplacian b.start.parent.length H-laplacian b.start.parent.length live) ≤
        η*initialMaxDegree b.start.parent.length b.start.live) ω),
    let P := configurableAdditiveProgram 2000 2001
    let n := b.start.parent.length
    let m := b.start.live.length
    let run := onlineStep P n m 0 m η b.start.live true S ω
    (∃ i, ch.outputs.length < (run^[i] ch).outputs.length) ∧
    ∀ ticks, let v := run^[ticks] ch
      v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      (readOutput v.machine).length ≤ rowCap ∧
      RegistersSupported regs (pausedYield P n m 0 m η b.start.live true ω v).machine ∧
      ∀ i (hi : i < (readOutput v.machine).length), let edge := (readOutput v.machine)[i]'hi
        edge.u < n ∧ edge.v < n)

private abbrev scheduler_sampler_activation_proposition_4 : Prop :=
  (∀ (strength : ℕ) (η : ℝ) (b : PieceBatch)
    (S : Strategy) (ω : BucketTape) (start ticks : ℕ) (ch : InteractionState)
    (mounted : ch = supplyRealParameter 2000 (10000*strength : ℕ) (supplyRealParameter 2001 0
      (interaction (sampledRefreshProgram strength) b.start.parent.length b.start.live.length 0 b.start.live.length
        η b.start.live true S ω start))),
    let P := configurableAdditiveProgram 2000 2001
    let v := (onlineStep P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true S ω)^[ticks] ch
    v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield →
    Nonempty (SchedulerSamplerCheckpoint strength η b S ω
      (pausedYield P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true ω v)))

abbrev scheduler_sampler_activation_proposition : Prop :=
  scheduler_sampler_activation_proposition_1 ∧ scheduler_sampler_activation_proposition_2 ∧ scheduler_sampler_activation_proposition_3 ∧ scheduler_sampler_activation_proposition_4

end AdaptiveRefresh.Main.Reduction
end


