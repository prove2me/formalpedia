-- Prove2me | Definitions.hex_95.hex_00.Def_AdaptiveRefresh_Main_Reduction_SchedulerRuntimeSampler
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerRuntimeSampler
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-18T16:33:44.956234+00:00
-- url     : https://prove2.me/theorems/950085d2-f7bf-5eab-8fdd-d379aa1337fd
-- title:
--   Certified sampler birth and erase boundaries
-- statement:
--   State the installed sampler callbacks with their tape, ledger, memory, and work certificates.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_a7.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsBatch

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open MeasureTheory
open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

def bernstein59BirthSpec
    (lead tail parkPre parkPost replayPre replayPost birthPre birthPost : OnlineProgram)
    (regs : List (Bool × ℕ)) {rootCallback callback resume gate erase childPC bits floor slots limit n m T K maxBirth : ℕ}
    {ε η confidence : ℝ} {G rows edges : Graph} {parents : List ℕ} {S : Strategy} {ω : BucketTape}
    {s : InteractionState} {full unread : Fin (slots+1) → BucketTape}
    {scan : FrameScanState} {key : ℕ} {rest : List PieceEdit} {final : List PieceBatch}
    {initial : Bool} {origin : ArithmeticState} {time : ℕ}
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) s)
    (logical : BernsteinReplayEdits scan (.create key parents edges::rest) final)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (kept : .remove key ∉ rest) (ηnonneg : 0 ≤ η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (seed : (true,2000) ∈ regs)
    (arrayRoom : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (room : s.machine.nr 59 < limit) (tapeRoom : limit ≤ slots+1) (rowFits : maxBirth ≤ 2^bits)
    (edgeCount : edges.length ≤ maxBirth) (valid : ValidGraph parents.length edges) (unit : UnweightedInput edges)
    (nativeRate : ℕ)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) (tolerance : s.machine.rm (s.machine.nr 57) = η)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (descriptorBase : s.machine.nr 57 = 8*2^bits) (inputBase : 18*2^bits ≤ s.machine.nr 58) : Prop :=
    let child := configurableAdditiveProgram 2000 2001
    let P := compiledSchedulerChild lead callback child tail
    let base := capacityBits (max 2 m)
    let strength := K*base^2
    let B := RAMImplementation.sampledTransferBounds strength ((base : ℝ)*confidence)
    let authorized := bernsteinSamplerAuthority P slots rootCallback callback resume n m T ε G S full
    let head := (onlineStep P n m 0 T ε G false S ω)^[4*bits+48] s
    let mountTicks := 4*bits+48+(((regs.length+1)*(4*bits+11)+4)+
      ((12*bits+45)+(7*parents.length+26*edges.length+43)))
    BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread (some authorized) →
    PositiveBounds B →
    initBudget B parents.length edges.length η ≤ (nativeRate : ℝ)*(2+parents.length+edges.length) →
    P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birthPre.length).map .core++replayPost →
    P = birthPre++schedulerBirthLaunchCode birthPre.length lead.length regs++birthPost →
    P = parkPre++(schedulerParkCode parkPre.length regs).map .core++
      (schedulerReconcileCode (parkPre.length+14*regs.length+24) replayPre.length).map .core++parkPost →
    parkPre.length = callback →
    lead.length < callback →
    RegistersSupported regs (activeChildState head.machine 0) →
    head.machine.rr 62 = (10000*strength : ℕ) →
    BernsteinReplayReach P slots lead.length n m T ε G S full time s unread →
    BernsteinQuiet P slots n m T ε G S (s,unread) mountTicks [lead.length] →
    (∀ slot i, full slot i ∈ Set.Ico (0 : ℝ) 1) →
    (∀ slot, full ∉ bernsteinChildBad slots lead.length rootCallback callback resume K n m T
      P ε confidence η G S slot) →
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
      ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          (advanceFrameReplay scan (.create key parents edges)) rest t.1,
        BernsteinSamplerArchive strength maxBirth slots B η next.pieces t.2 (some authorized) ∧
        BernsteinReplayMemory initial limit origin t.1.machine ∧
        t.1.outputs = s.outputs ∧ t.1.G = s.G ∧ t.1.work = s.work+ticks ∧
        t.1.machine.nr 59 = s.machine.nr 59+1 ∧
        SchedulerPrivateArrays (3*(limit*maxBirth+1)) (s.machine.nr 58) (s.machine.nr 59)
          s.machine t.1.machine (childInputCells parents.length edges.length) ∧
        ticks ≤ (1024*(regs.length+1)*(bits+1)^2*(nativeRate+1))*pieceEditRecords (.create key parents edges) ∧
        next.pieces.slot key = s.machine.nr 59 ∧ (next.pieces.paused key).outputs.length = 1 ∧
        (∀ other, other ≠ key → next.pieces.slot other = ready.pieces.slot other ∧
          next.pieces.paused other = ready.pieces.paused other) ∧
        (∀ full seen, unreadActivationTapes full seen = unread →
          let slot : Fin (slots+1) := ⟨s.machine.nr 59,room.trans_le tapeRoom⟩
          let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
          let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
          counter^[ticks] (s,seen) =
            (t.1,Function.update seen slot (seen slot+(next.pieces.paused key).history.2.2.length))) ∧
        Nonempty (SchedulerChildVisit P
          (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
          mountTicks callback lead.length (schedulerChildEntry lead.length child child.length)
          (s.machine.nr 59) ticks (schedulerCallbackEnd parkPre.length replayPre.length regs)) ∧
        BernsteinReplayReach P slots lead.length n m T ε G S full (ticks+time) t.1 t.2 ∧
        (∀ j : Fin (slots+1), j.val ≠ s.machine.nr 59 → t.2 j = unread j) ∧
        SchedulerParkedBirthInput child lead.length (s.machine.nr 58)
          (s.machine.nr 58+childInputCells parents.length edges.length) η parents edges
          (next.pieces.paused key) (next.pieces.buffers key)

def bernstein59EraseSpec
    (lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ)) {rootCallback callback gate birth childPC bits floor slots limit n m T strength maxBirth dispatchLimit : ℕ}
    {ε η : ℝ} {B : ResourceBounds} {G rows : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState} {full unread : Fin (slots+1) → BucketTape}
    {scan : FrameScanState} {key id : ℕ} {rest : List PieceEdit} {final : List PieceBatch}
    {initial : Bool} {origin : ArithmeticState}
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge key id::rest) s)
    (logical : BernsteinReplayEdits scan (.eraseEdge key id::rest) final)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (unique : (scan.batches.map fun b => b.start.key).Nodup)
    (kept : .remove key ∉ rest) (strengthPos : 1 ≤ strength) (accuracy : 0 < η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (rowFits : maxBirth ≤ 2^bits)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) : Prop :=
    let child := configurableAdditiveProgram 2000 2001
    let P := compiledSchedulerChild lead callback child tail
    let auth := bernsteinSamplerAuthority P slots rootCallback callback resumePre.length n m T ε G S full
    let step := bernsteinRoutedStep slots P n m T ε G S
    let header := (onlineStep P n m 0 T ε G false S ω)^[4*bits+38] s
    let deliveryTicks := ((4*bits+13)+(6+((24+regs.length*(4*bits+11))+(4*bits+13))))+(4*bits+38)
    BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread (some auth) →
    P = replayPre++(schedulerFrameReplayCode replayPre.length gate erasePre.length birth).map .core++replayPost →
    P = erasePre++schedulerEraseCode erasePre.length resumePre.length regs++erasePost →
    P = parkPre++(schedulerParkCode parkPre.length regs).map .core++
      (schedulerReconcileCode (parkPre.length+14*regs.length+24) replayPre.length).map .core++parkPost →
    parkPre.length = callback → RegistersSupported regs (activeChildState header.machine 0) →
    (∀ b ∈ scan.batches, b.start.key = key →
      let buffers := ready.pieces.buffers b.start.key
      let target := schedulerChildEntry lead.length child (ready.pieces.paused b.start.key).machine.pc
      (∃ before after : List ℕ, P = resumePre++(resumeDispatchCode resumePre.length (before++target::after)).map .core++
        resumePost ∧ (∀ addr ∈ before, addr < target) ∧ before.length ≤ dispatchLimit) ∧
      (∃ old, ChildInputArrays buffers b.start.parent.length b.start.live.length η b.start.live old) ∧
      buffers.nr 54 = target ∧ buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19 ∧
      ChildArray buffers.nm (buffers.nr 19+4) b.start.parent.length b.start.parent ∧
      buffers.nr 19+4+b.start.parent.length ≤ floor ∧ 3*(limit*maxBirth+1) < buffers.nr 19 ∧
      (∀ a ∈ scan.batches, 3*(limit*maxBirth+1) < metadataHead (atContext s.machine (ready.pieces.slot a.start.key)) ∧
        metadataHead (atContext s.machine (ready.pieces.slot a.start.key))+9 ≤ buffers.nr 19) ∧
      (∀ j, 17 ≤ j → j ≤ 20 → 3*(limit*maxBirth+1) < buffers.nr j ∧
        metadataHead (atContext s.machine (ready.pieces.slot b.start.key))+9 ≤ buffers.nr j)) →
    (∀ b ∈ scan.batches, b.start.key = key → ∀ slot : Fin (slots+1),
      slot.val = ready.pieces.slot b.start.key →
      ∀ mount, SchedulerEraseMountTrace P bits regs.length erasePre.length
        (erasePre.length+(schedulerEraseCode erasePre.length resumePre.length regs).length)
        resumePre.length n m T mount slot.val ε G S ω s →
      ∃ time, Bernstein59ResumeAnchor P slots rootCallback callback resumePre.length n m T ε G S full
        slot (ready.pieces.paused b.start.key).history time deliveryTicks s unread) →
    ∃ ticks, let t := step^[ticks] (s,unread)
      ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          (advanceFrameReplay scan (.eraseEdge key id)) rest t.1,
        BernsteinSamplerArchive strength maxBirth slots B η next.pieces t.2 (some auth) ∧
        BernsteinReplayMemory initial limit origin t.1.machine ∧
        t.1.outputs = s.outputs ∧ t.1.G = s.G ∧ t.1.work = s.work+ticks ∧ t.1.machine.nr 59 = s.machine.nr 59 ∧
        SchedulerPrivateArrays (3*(limit*maxBirth+1)) ((ready.pieces.buffers key).nr 19)
          (ready.pieces.slot key) s.machine t.1.machine ∧
        BernsteinDeletionReceipt (ready.pieces.paused key) (next.pieces.paused key)
          (2048*(regs.length+dispatchLimit+1)*(bits+1)^2) ticks ∧
        SchedulerEraseArrayFrame (3*(limit*maxBirth+1)) ((ready.pieces.buffers key).nr 19)
          (ready.pieces.slot key) s.machine t.1.machine ∧
        next.pieces.slot = ready.pieces.slot ∧
        (∀ other, other ≠ key → next.pieces.paused other = ready.pieces.paused other) ∧
        (∀ (full : Fin (slots+1) → BucketTape) (seen : Fin (slots+1) → ℕ)
            (fits : ready.pieces.slot key < slots+1), unreadActivationTapes full seen = unread →
          let selected : Fin (slots+1) := ⟨ready.pieces.slot key,fits⟩
          let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
          let count := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
          count^[ticks] (s,seen) = (t.1,Function.update seen selected
            (seen selected+((next.pieces.paused key).history.2.2.length-(ready.pieces.paused key).history.2.2.length)))) ∧
        (∀ b ∈ scan.batches, b.start.key = key →
          SchedulerParkedEraseInput child lead.length η b id (ready.pieces.paused key) (next.pieces.paused key)
            (ready.pieces.buffers key) (next.pieces.buffers key)) ∧
        (∃ mount, SchedulerEraseMountTrace P bits regs.length erasePre.length
          (erasePre.length+(schedulerEraseCode erasePre.length resumePre.length regs).length)
          resumePre.length n m T mount (ready.pieces.slot key) ε G S ω s ∧
          Nonempty (SchedulerChildVisit P (fun i => ((step^[i]) (s,unread)).1)
          mount callback lead.length (schedulerChildEntry lead.length child child.length) (ready.pieces.slot key) ticks
          (schedulerCallbackEnd parkPre.length replayPre.length regs)))

set_option maxHeartbeats 1500000 in
def bernsteinReplay_runBirthSpec {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (lead tail parkPre parkPost replayPre replayPost birthPre birthPost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (callback gate erase childPC bits floor slots limit n m T strength maxBirth : ℕ)
    (ε η : ℝ) (B : ResourceBounds) (G rows edges : Graph) (parents : List ℕ)
    (S strategy : Strategy) (ω tape : BucketTape)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (scan : FrameScanState) (key : ℕ) (rest : List PieceEdit) (final : List PieceBatch)
    (initial : Bool) (origin : ArithmeticState)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) s)
    (logical : BernsteinReplayEdits scan (.create key parents edges::rest) final)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread authority)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (kept : .remove key ∉ rest) (bounds : PositiveBounds B) (ηnonneg : 0 ≤ η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (seed : (true,2000) ∈ regs)
    (arrayRoom : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (room : s.machine.nr 59 < limit) (tapeRoom : limit ≤ slots+1) (rowFits : maxBirth ≤ 2^bits)
    (authorized : match authority with
      | none => True
      | some valid => valid (s.machine.nr 59) strategy tape)
    (edgeCount : edges.length ≤ maxBirth)
    (validBirth : ValidGraph parents.length edges) (unitBirth : UnweightedInput edges)
    (unitTape : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1)
    (nativeRate : ℕ)
    (initialBudget : initBudget B parents.length edges.length η ≤ (nativeRate : ℝ)*(2+parents.length+edges.length))
    (stream : unread ⟨s.machine.nr 59,room.trans_le tapeRoom⟩ = tape)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) (tolerance : s.machine.rm (s.machine.nr 57) = η)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (descriptorBase : s.machine.nr 57 = 8*2^bits) (inputBase : 18*2^bits ≤ s.machine.nr 58) : Prop :=
    let child := configurableAdditiveProgram 2000 2001
    let P := compiledSchedulerChild lead callback child tail
    let step := bernsteinRoutedStep slots P n m T ε G S
    let header := (onlineStep P n m 0 T ε G false S ω)^[4*bits+48] s
    let mountTicks := 4*bits+48+(((regs.length+1)*(4*bits+11)+4)+((12*bits+45)+(7*parents.length+26*edges.length+43)))
    P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birthPre.length).map .core++replayPost →
    P = birthPre++schedulerBirthLaunchCode birthPre.length lead.length regs++birthPost →
    P = parkPre++(schedulerParkCode parkPre.length regs).map .core++
      (schedulerReconcileCode (parkPre.length+14*regs.length+24) replayPre.length).map .core++parkPost →
    parkPre.length = callback → RegistersSupported regs (activeChildState header.machine 0) →
    header.machine.rr 62 = (10000*strength : ℕ) →
    (let mounted := (step^[mountTicks] (s,unread)).1;
      mounted.machine.pc = lead.length → mounted.done = false → mounted.machine.halted = false →
      mounted.machine.nr 1 = s.machine.nr 59 → ChildInputArrays mounted.machine parents.length edges.length η edges ([],[]) →
      Successful (RAMImplementation.sampledRefreshProgram strength) B parents.length edges.length 0 edges.length η edges true strategy
        (fun live H => opNorm (laplacian parents.length H-laplacian parents.length live) ≤
          η*initialMaxDegree parents.length edges) tape) →
    ∃ ticks, let t := step^[ticks] (s,unread)
      ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          (advanceFrameReplay scan (.create key parents edges)) rest t.1,
        BernsteinSamplerArchive strength maxBirth slots B η next.pieces t.2 authority ∧
        BernsteinReplayMemory initial limit origin t.1.machine ∧
        t.1.outputs = s.outputs ∧ t.1.G = s.G ∧ t.1.work = s.work+ticks ∧
        t.1.machine.nr 59 = s.machine.nr 59+1 ∧
        SchedulerPrivateArrays (3*(limit*maxBirth+1)) (s.machine.nr 58) (s.machine.nr 59) s.machine t.1.machine
          (childInputCells parents.length edges.length) ∧
        ticks ≤ (1024*(regs.length+1)*(bits+1)^2*(nativeRate+1))*pieceEditRecords (.create key parents edges) ∧
        next.pieces.slot key = s.machine.nr 59 ∧ (next.pieces.paused key).outputs.length = 1 ∧
        (∀ other, other ≠ key → next.pieces.slot other = ready.pieces.slot other ∧
          next.pieces.paused other = ready.pieces.paused other) ∧
        (∀ full seen, unreadActivationTapes full seen = unread →
          let slot : Fin (slots+1) := ⟨s.machine.nr 59,room.trans_le tapeRoom⟩
          let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
          let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
          counter^[ticks] (s,seen) =
            (t.1,Function.update seen slot (seen slot+(next.pieces.paused key).history.2.2.length))) ∧
        Nonempty (SchedulerChildVisit P (fun i => ((step^[i]) (s,unread)).1)
          (4*bits+48+(((regs.length+1)*(4*bits+11)+4)+((12*bits+45)+(7*parents.length+26*edges.length+43))))
          callback lead.length (schedulerChildEntry lead.length child child.length) (s.machine.nr 59) ticks
          (schedulerCallbackEnd parkPre.length replayPre.length regs)) ∧
        SchedulerParkedBirthInput child lead.length (s.machine.nr 58)
          (s.machine.nr 58+childInputCells parents.length edges.length) η parents edges
          (next.pieces.paused key) (next.pieces.buffers key)

set_option maxHeartbeats 1500000 in
def bernsteinReplay_runEraseSpec {Authorized : ℕ → Strategy → BucketTape → Prop}
    (lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (callback gate birth childPC bits floor slots limit n m T strength maxBirth dispatchLimit : ℕ)
    (ε η : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (scan : FrameScanState) (key id : ℕ) (rest : List PieceEdit) (final : List PieceBatch)
    (initial : Bool) (origin : ArithmeticState)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge key id::rest) s)
    (logical : BernsteinReplayEdits scan (.eraseEdge key id::rest) final)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (choose : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread (some Authorized))
    (unique : (scan.batches.map fun b => b.start.key).Nodup)
    (kept : .remove key ∉ rest) (strengthPos : 1 ≤ strength) (accuracy : 0 < η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (rowFits : maxBirth ≤ 2^bits)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) : Prop :=
    let child := configurableAdditiveProgram 2000 2001
    let P := compiledSchedulerChild lead callback child tail
    let step := bernsteinRoutedStep slots P n m T ε G S
    let header := (onlineStep P n m 0 T ε G false S ω)^[4*bits+38] s
    P = replayPre++(schedulerFrameReplayCode replayPre.length gate erasePre.length birth).map .core++replayPost →
    P = erasePre++schedulerEraseCode erasePre.length resumePre.length regs++erasePost →
    P = parkPre++(schedulerParkCode parkPre.length regs).map .core++
      (schedulerReconcileCode (parkPre.length+14*regs.length+24) replayPre.length).map .core++parkPost →
    parkPre.length = callback → RegistersSupported regs (activeChildState header.machine 0) →
    (∀ b ∈ scan.batches, b.start.key = key →
      let buffers := ready.pieces.buffers b.start.key
      let target := schedulerChildEntry lead.length child (ready.pieces.paused b.start.key).machine.pc
      (∃ before after : List ℕ, P = resumePre++(resumeDispatchCode resumePre.length (before++target::after)).map .core++
        resumePost ∧ (∀ addr ∈ before, addr < target) ∧ before.length ≤ dispatchLimit) ∧
      (∃ old, ChildInputArrays buffers b.start.parent.length b.start.live.length η b.start.live old) ∧
      buffers.nr 54 = target ∧ buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19 ∧
      ChildArray buffers.nm (buffers.nr 19+4) b.start.parent.length b.start.parent ∧
      buffers.nr 19+4+b.start.parent.length ≤ floor ∧ 3*(limit*maxBirth+1) < buffers.nr 19 ∧
      (∀ a ∈ scan.batches, 3*(limit*maxBirth+1) < metadataHead (atContext s.machine (ready.pieces.slot a.start.key)) ∧
        metadataHead (atContext s.machine (ready.pieces.slot a.start.key))+9 ≤ buffers.nr 19) ∧
      (∀ j, 17 ≤ j → j ≤ 20 → 3*(limit*maxBirth+1) < buffers.nr j ∧
        metadataHead (atContext s.machine (ready.pieces.slot b.start.key))+9 ≤ buffers.nr j)) →
    (∀ b ∈ scan.batches, b.start.key = key →
      ∀ actual : BernsteinLiveSampler strength maxBirth B η b (ready.pieces.paused b.start.key),
        Authorized (ready.pieces.slot b.start.key) actual.strategy actual.tape →
        ∀ mount, SchedulerEraseMountTrace P bits regs.length erasePre.length
          (erasePre.length+(schedulerEraseCode erasePre.length resumePre.length regs).length)
          resumePre.length n m T mount (ready.pieces.slot b.start.key) ε G S ω s →
        let ticks := ((4*bits+13)+(6+((24+regs.length*(4*bits+11))+(4*bits+13))))+(4*bits+38)
        let delivered := (step^[ticks] (s,unread)).1
        delivered.machine.pc = resumePre.length → delivered.done = false → delivered.machine.halted = false →
        delivered.machine.nr 1 = ready.pieces.slot b.start.key →
        ChildInputArrays delivered.machine b.start.parent.length b.start.live.length η b.start.live ([1,id],[]) →
        actual.strategy (ready.pieces.paused b.start.key).history = ([1,id],[])) →
    ∃ ticks, let t := step^[ticks] (s,unread)
      ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          (advanceFrameReplay scan (.eraseEdge key id)) rest t.1,
        BernsteinSamplerArchive strength maxBirth slots B η next.pieces t.2 (some Authorized) ∧
        BernsteinReplayMemory initial limit origin t.1.machine ∧
        t.1.outputs = s.outputs ∧ t.1.G = s.G ∧ t.1.work = s.work+ticks ∧ t.1.machine.nr 59 = s.machine.nr 59 ∧
        SchedulerPrivateArrays (3*(limit*maxBirth+1)) ((ready.pieces.buffers key).nr 19)
          (ready.pieces.slot key) s.machine t.1.machine ∧
        BernsteinDeletionReceipt (ready.pieces.paused key) (next.pieces.paused key)
          (2048*(regs.length+dispatchLimit+1)*(bits+1)^2) ticks ∧
        SchedulerEraseArrayFrame (3*(limit*maxBirth+1)) ((ready.pieces.buffers key).nr 19)
          (ready.pieces.slot key) s.machine t.1.machine ∧
        next.pieces.slot = ready.pieces.slot ∧
        (∀ other, other ≠ key → next.pieces.paused other = ready.pieces.paused other) ∧
        (∀ (full : Fin (slots+1) → BucketTape) (seen : Fin (slots+1) → ℕ)
            (fits : ready.pieces.slot key < slots+1), unreadActivationTapes full seen = unread →
          let selected : Fin (slots+1) := ⟨ready.pieces.slot key,fits⟩
          let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
          let count := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
          count^[ticks] (s,seen) = (t.1,Function.update seen selected
            (seen selected+((next.pieces.paused key).history.2.2.length-(ready.pieces.paused key).history.2.2.length)))) ∧
        (∀ b ∈ scan.batches, b.start.key = key →
          SchedulerParkedEraseInput child lead.length η b id (ready.pieces.paused key) (next.pieces.paused key)
            (ready.pieces.buffers key) (next.pieces.buffers key)) ∧
        (∃ mount, SchedulerEraseMountTrace P bits regs.length erasePre.length
          (erasePre.length+(schedulerEraseCode erasePre.length resumePre.length regs).length)
          resumePre.length n m T mount (ready.pieces.slot key) ε G S ω s ∧
          Nonempty (SchedulerChildVisit P (fun i => ((step^[i]) (s,unread)).1) mount callback lead.length
          (schedulerChildEntry lead.length child child.length) (ready.pieces.slot key) ticks
          (schedulerCallbackEnd parkPre.length replayPre.length regs)))

end AdaptiveRefresh.Main.Reduction


