-- Prove2me | Definitions.hex_a7.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsBatch
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsBatch
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-17T01:37:37.781491+00:00
-- url     : https://prove2.me/theorems/a7f874ee-4a57-59ff-b143-981177b9e4f7
-- title:
--   Mounted sampler activation and edit state
-- statement:
--   Describe the configured sampler and the actual birth and erase continuations of the replay loop.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_20.hex_ec.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsCore
import Definitions.hex_f9.hex_99.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsReplayPrefix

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

private abbrev scheduler_mounted_edit_proposition_13 : Prop :=
  (∀ {P : OnlineProgram} {slots decomposition piece n m T mounted callback lo hi slot ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState} {tapes full : Fin (slots+1) → BucketTape}
    (yields seen : Fin (slots+1) → ℕ) (stream : unreadActivationTapes full seen = tapes)
    (visit : SchedulerPrivateVisit (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,tapes)).1)
      mounted callback lo hi slot ticks)
    (rootOutside : decomposition < lo ∨ hi ≤ decomposition) (pieceOutside : piece < lo ∨ hi ≤ piece)
    (callbackAt : callback = decomposition ∨ callback = piece) (fits : slot < slots+1),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun q => schedulerActiveSlot slots q.1)
      (monitorScheduler slots decomposition piece advance) full
    let selected : Fin (slots+1) := ⟨slot,fits⟩
    let before := (monitor^[mounted] ((s,yields),seen)).1.2
    (monitor^[visit.index+1] ((s,yields),seen)).1.2 = Function.update before selected (before selected+1))

private abbrev scheduler_mounted_edit_proposition_14 : Prop :=
  (∀ (lead tail child parkPre parkPost : OnlineProgram) (regs : List (Bool × ℕ))
    (callback dispatch slots ledgerSlots rowCap n m T cT childPC bits floor : ℕ) (ε η : ℝ) (G initial rows : Graph)
    (S virtualStrategy : Strategy) (ω virtualTape : BucketTape) (s ch : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (row : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (parents : List ℕ)
    (scan : FrameScanState) (edit : PieceEdit) (rest : List PieceEdit) (key prefixTicks : ℕ)
    (ready : SchedulerPassInvariant regs dispatch childPC bits 1 floor rows scan (edit::rest) s)
    (liveEdit : (∃ id, edit = .eraseEdge key id) ∨ ∃ parents edges, edit = .create key parents edges)
    (unmarked : scan.ranks key = 0) (rootFits : 1 < 2^bits)
    (layout : compiledSchedulerChild lead callback child tail = parkPre ++
      (schedulerParkCode parkPre.length regs).map .core ++
      (schedulerReconcileCode (parkPre.length+14*regs.length+24) dispatch).map .core ++ parkPost)
    (callbackAddress : parkPre.length = callback)
    (registryExtra : InteractionState → ∀ t : ArithmeticState, SchedulerLiveLedger regs (advancePieceBatches scan.batches edit) t → Prop),
    let P := compiledSchedulerChild lead callback child tail
    let mounted := (onlineStep P n m 0 T ε G false S ω)^[prefixTicks] s
    let advance z x := onlineStep P n m 0 T ε G false S (fun _ => x) z
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun z => popActivationTape (schedulerActiveSlot slots z))
    SchedulerMountedEdit bits floor rows rest s mounted prefixTicks →
    mounted.machine.pc = schedulerChildEntry lead.length child ch.machine.pc →
    ch.machine = activeChildState mounted.machine ch.machine.pc →
    ChildInputArrays mounted.machine parents.length initial.length η initial ch.message →
    ChildLogConfigured mounted.machine →
    tapes (schedulerActiveSlot slots mounted) = (fun i => virtualTape (ch.history.2.2.length+i)) →
    (∃ i, ch.outputs.length <
      ((onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape)^[i] ch).outputs.length) →
    (∀ ticks, let v := (onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape)^[ticks] ch
      v.done = false → v.machine.halted = false → child[v.machine.pc]? = some .yield →
      v.outputs = ch.outputs → (readOutput v.machine).length ≤ rowCap ∧
        RegistersSupported regs (pausedYield child parents.length initial.length 0 cT η initial true virtualTape v).machine ∧
        ∀ i (hi : i < (readOutput v.machine).length), let e := (readOutput v.machine)[i]'hi
          e.u < parents.length ∧ e.v < parents.length) →
    SchedulerLedgerContents mounted.machine row nodes →
    row (mounted.machine.nr 1) = (fun i => (readOutput ch.machine)[i]?.bind (projectLedgerEdge parents)) →
    mounted.machine.nr 37 = ch.machine.nm 0 → ch.machine.nm 0 ≤ rowCap →
    mounted.machine.nr 40 = mounted.machine.nr 38 → rowCap ≤ 2^bits →
    mounted.machine.nr 1 < mounted.machine.nr 59 → mounted.machine.nr 59 ≤ 2^bits → mounted.machine.nr 1 < ledgerSlots →
    (∀ ctx i, (row ctx i).isSome = true → ctx < ledgerSlots ∧ i < rowCap) →
    ChildArray mounted.machine.nm (mounted.machine.nr 19+4) parents.length parents →
    mounted.machine.nr 19+4+parents.length ≤ floor →
    (mounted.machine.nr 19+4+parents.length ≤ metadataHead mounted.machine ∨
      metadataHead mounted.machine+9 ≤ mounted.machine.nr 19+4) →
    metadataHead mounted.machine+9 ≤ floor →
    3*(ledgerSlots*rowCap+1) < mounted.machine.nr 19+4 → 3*(ledgerSlots*rowCap+1) < metadataHead mounted.machine →
    (∀ (t : ArithmeticState) (k : ℕ) (nextNodes : ℕ → List ℕ),
      let v := (onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape)^[k] ch
      let paused := pausedYield child parents.length initial.length 0 cT η initial true virtualTape v
      let nextPC := schedulerChildEntry lead.length child (v.machine.pc+1)
      v.done = false → v.machine.halted = false → child[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      paused.G = ch.G →
      StoredChild regs (atContext t (mounted.machine.nr 1)) paused.machine →
      SchedulerLedgerContents t
        (Function.update row (mounted.machine.nr 1)
          (fun i => (readOutput paused.machine)[i]?.bind (projectLedgerEdge parents))) nextNodes →
      (∀ j : Fin 9, t.nm (metadataHead mounted.machine+j.val) =
        if j.val = 8 then nextPC else mounted.machine.nr (childMetadataRegisters[j.val]'j.isLt)) →
      SchedulerPrivateCommitFrame ledgerSlots rowCap mounted.machine t →
      ∃ r : SchedulerLiveLedger regs (advancePieceBatches scan.batches edit) t, registryExtra paused t r) →
    ∃ (k ticks : ℕ) (stores : List (Bool × ℕ)),
      let v := (onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape)^[k] ch
      let paused := pausedYield child parents.length initial.length 0 cT η initial true virtualTape v
      let t := (routed^[ticks] (s,tapes)).1
      let gap := max (ch.machine.nm 0) (v.machine.nm 0)-min (ch.machine.nm 0) (v.machine.nm 0)
      let r := 28*bits+197
      let b := 1+(bits+4)*(11+4*(bits+4))
      ticks ≤ prefixTicks+(k*(4*bits+18)+2)+(regs.length*(4*bits+11)+24)+
        (12*bits+46+gap*(3+r)+stores.length*(23+2*b+r)) ∧ stores.length ≤ k ∧
      (∃ ready : SchedulerPassInvariant regs dispatch childPC bits 1 floor rows (advanceFrameReplay scan edit) rest t,
        registryExtra paused t.machine (by
          have same : (advanceFrameReplay scan edit).batches = advancePieceBatches scan.batches edit := by
            rcases liveEdit with ⟨i,rfl⟩ | ⟨labels,edges,rfl⟩ <;> simp [advanceFrameReplay,unmarked]
          exact cast (congrArg (fun batches => SchedulerLiveLedger regs batches t.machine) same) ready.pieces)) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧ v.outputs = ch.outputs ∧
      (routed^[ticks] (s,tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots mounted) (fun i => virtualTape (v.history.2.2.length+i)) ∧
      (∀ full seen, unreadActivationTapes full seen = tapes →
        let slot := schedulerActiveSlot slots mounted
        let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
        counter^[ticks] (s,seen) = (t,Function.update seen slot
          (seen slot+(v.history.2.2.length-ch.history.2.2.length)))) ∧
      Nonempty (SchedulerChildVisit P (fun i => ((routed^[i]) (s,tapes)).1) prefixTicks callback lead.length
        (schedulerChildEntry lead.length child child.length) (mounted.machine.nr 1) ticks
          (schedulerCallbackEnd parkPre.length dispatch regs)))

private abbrev scheduler_mounted_edit_proposition_15 : Prop :=
  (∀ (lead tail parkPre parkPost replayPre replayPost birthPre birthPost : OnlineProgram)
    (regs : List (Bool × ℕ)) (callback publish erase childPC bits floor slots ledgerSlots rowCap n m T strength : ℕ)
    (ε η : ℝ) (G rows edges : Graph) (S virtualStrategy : Strategy) (ω virtualTape : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (scan : FrameScanState)
    (key : ℕ) (parents : List ℕ) (rest : List PieceEdit) (B : ResourceBounds)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) s)
    (ranks : scan.ranks = fun k => lastRemovalRank k (.create key parents edges::rest))
    (survives : .remove key ∉ rest) (fresh : ∀ b ∈ scan.batches, b.start.key ≠ key)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (seed : (true,2000) ∈ regs)
    (arena : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (positive : 2 ≤ s.machine.nr 59) (slotFit : s.machine.nr 59 < ledgerSlots) (tapeFit : s.machine.nr 59 < slots+1)
    (nextFit : s.machine.nr 59+1 ≤ 2^bits) (rootFits : 1 < 2^bits)
    (freshNat : contextBankView s.machine.nm floor bits (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm floor bits (s.machine.nr 59) = fun _ => 0)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) (tolerance : s.machine.rm (s.machine.nr 57) = η)
    (cap : rowCap ≤ 2^bits) (birthRows : edges.length ≤ rowCap)
    (oldRows : ∀ b ∈ scan.batches, (readOutput (ready.pieces.paused b.start.key).machine).length ≤ rowCap)
    (privateTape : tapes ⟨s.machine.nr 59,tapeFit⟩ = virtualTape)
    (separated : 3*(ledgerSlots*rowCap+1) < s.machine.nr 58)
    (metaNew : 3*(ledgerSlots*rowCap+1) < metadataHead (atContext s.machine (s.machine.nr 59)) ∧
      metadataHead (atContext s.machine (s.machine.nr 59))+9 ≤ s.machine.nr 58)
    (metaOld : ∀ b ∈ scan.batches,
      3*(ledgerSlots*rowCap+1) < metadataHead (atContext s.machine (ready.pieces.slot b.start.key)) ∧
      metadataHead (atContext s.machine (ready.pieces.slot b.start.key))+9 ≤ s.machine.nr 58),
    let child : OnlineProgram := configurableAdditiveProgram 2000 2001
    let P : OnlineProgram := compiledSchedulerChild lead callback child tail
    let advance (z : InteractionState) (x : ℝ) := onlineStep P n m 0 T ε G false S (fun _ => x) z
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun z => popActivationTape (schedulerActiveSlot slots z))
    let header := (onlineStep P n m 0 T ε G false S ω)^[4*bits+48] s
    let batch := initialPieceBatch (newPiece key parents edges)
    P = replayPre ++ (schedulerFrameReplayCode replayPre.length publish erase birthPre.length).map .core ++ replayPost →
    P = birthPre ++ schedulerBirthLaunchCode birthPre.length lead.length regs ++ birthPost →
    P = parkPre ++ (schedulerParkCode parkPre.length regs).map .core ++
      (schedulerReconcileCode (parkPre.length+14*regs.length+24) replayPre.length).map .core ++ parkPost →
    parkPre.length = callback → RegistersSupported regs (activeChildState header.machine 0) →
    header.machine.rr 62 = (10000*strength : ℕ) →
    (let ticks := schedulerLiveBirthMountTicks bits regs.length parents.length edges.length
      let mounted := (routed^[ticks] (s,tapes)).1
      mounted.machine.pc = lead.length → mounted.done = false → mounted.machine.halted = false →
      mounted.machine.nr 1 = s.machine.nr 59 → ChildInputArrays mounted.machine parents.length edges.length η edges ([],[]) →
      Successful (sampledRefreshProgram strength) B parents.length edges.length 0 edges.length η edges true virtualStrategy
        (fun live H => opNorm (laplacian parents.length H-laplacian parents.length live) ≤
          η*initialMaxDegree parents.length edges) virtualTape) →
    ∃ (virtualTicks ticks : ℕ), let t : InteractionState := (routed^[ticks] (s,tapes)).1
      ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan (.create key parents edges)) rest t,
        t.outputs = s.outputs ∧ t.G = s.G ∧ t.work = s.work+ticks ∧
          ticks ≤ schedulerLiveBirthTickLimit bits regs.length parents.length edges.length virtualTicks ∧
          Nonempty (SchedulerSamplerCheckpoint strength η batch virtualStrategy virtualTape (next.pieces.paused key)) ∧
          next.pieces.slot key = s.machine.nr 59 ∧ t.machine.nr 59 = s.machine.nr 59+1 ∧
          (∀ other, other ≠ key → next.pieces.slot other = ready.pieces.slot other ∧
            next.pieces.paused other = ready.pieces.paused other) ∧
          (next.pieces.paused key).work = virtualTicks+1 ∧ (next.pieces.paused key).outputs.length = 1 ∧
          (routed^[ticks] (s,tapes)).2 = Function.update tapes ⟨s.machine.nr 59,tapeFit⟩
            (fun i => virtualTape ((next.pieces.paused key).history.2.2.length+i)) ∧
          Successful (sampledRefreshProgram strength) B parents.length edges.length 0 edges.length η edges true
            virtualStrategy (fun live H => opNorm (laplacian parents.length H-laplacian parents.length live) ≤
              η*initialMaxDegree parents.length edges) virtualTape ∧
          SchedulerPrivateTransition s.machine t.machine (s.machine.nr 59) ∧
          SchedulerPrivateArrays (3*(ledgerSlots*rowCap+1)) (s.machine.nr 58) (s.machine.nr 59) s.machine t.machine
            (childInputCells parents.length edges.length) ∧
          (∀ (full : Fin (slots+1) → BucketTape) (seen : Fin (slots+1) → ℕ), unreadActivationTapes full seen = tapes →
            let slot := (⟨s.machine.nr 59,tapeFit⟩ : Fin (slots+1))
            let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
            counter^[ticks] (s,seen) =
              (t,Function.update seen slot (seen slot+(next.pieces.paused key).history.2.2.length))) ∧
        Nonempty (SchedulerChildVisit P (fun (i : ℕ) => ((routed^[i]) (s,tapes)).1)
          (schedulerLiveBirthMountTicks bits regs.length parents.length edges.length)
          callback lead.length (schedulerChildEntry lead.length child child.length) (s.machine.nr 59) ticks
          (schedulerCallbackEnd parkPre.length replayPre.length regs)) ∧
        SchedulerParkedBirthInput child lead.length (s.machine.nr 58)
          (s.machine.nr 58+childInputCells parents.length edges.length) η parents edges
          (next.pieces.paused key) (next.pieces.buffers key))

private abbrev scheduler_mounted_edit_proposition_16 : Prop :=
  (∀ (lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (before after : List ℕ)
    (callback publish birth childPC bits floor slots ledgerSlots rowCap n m T strength : ℕ)
    (ε η : ℝ) (G rows : Graph) (S virtualStrategy : Strategy) (ω virtualTape : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (scan : FrameScanState)
    (batch : PieceBatch) (id : ℕ) (rest : List PieceEdit) (B : ResourceBounds)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge batch.start.key id::rest) s)
    (ranks : scan.ranks = fun k => lastRemovalRank k (.eraseEdge batch.start.key id::rest))
    (survives : .remove batch.start.key ∉ rest) (member : batch ∈ scan.batches)
    (present : ∃ e ∈ batch.checkpoint.live, e.id = id)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (saved : SchedulerSamplerCheckpoint strength η batch virtualStrategy virtualTape (ready.pieces.paused batch.start.key))
    (strengthPos : 1 ≤ strength) (validBirth : ValidGraph batch.start.parent.length batch.start.live)
    (unitBirth : UnweightedInput batch.start.live) (positiveη : 0 < η) (unitTape : ∀ i, virtualTape i ∈ Set.Ico (0 : ℝ) 1)
    (horizon : (ready.pieces.paused batch.start.key).outputs.length ≤ batch.start.live.length)
    (born : batch.start.live = batch.checkpoint.birth) (parent : batch.start.parent = batch.checkpoint.parent)
    (success : Successful (sampledRefreshProgram strength) B batch.start.parent.length batch.start.live.length 0
      batch.start.live.length η batch.start.live true virtualStrategy
      (fun live H => opNorm (laplacian batch.start.parent.length H-laplacian batch.start.parent.length live) ≤
        η*initialMaxDegree batch.start.parent.length batch.start.live) virtualTape)
    (slotFit : s.machine.nr 59 ≤ ledgerSlots) (tapeFit : ready.pieces.slot batch.start.key < slots+1)
    (rootFits : 1 < 2^bits) (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0)
    (logStride : s.machine.nr 41 = 8*2^bits) (rootStride : s.machine.nr 61 = 2*2^bits)
    (cap : rowCap ≤ 2^bits) (birthRows : batch.start.live.length ≤ rowCap)
    (oldRows : ∀ b ∈ scan.batches, (readOutput (ready.pieces.paused b.start.key).machine).length ≤ rowCap)
    (privateTape : tapes ⟨ready.pieces.slot batch.start.key,tapeFit⟩ =
      fun i => virtualTape ((ready.pieces.paused batch.start.key).history.2.2.length+i)),
    let child : OnlineProgram := configurableAdditiveProgram 2000 2001
    let P : OnlineProgram := compiledSchedulerChild lead callback child tail
    let advance (z : InteractionState) (x : ℝ) := onlineStep P n m 0 T ε G false S (fun _ => x) z
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun z => popActivationTape (schedulerActiveSlot slots z))
    let paused := ready.pieces.paused batch.start.key
    let buffers := ready.pieces.buffers batch.start.key
    let target := schedulerChildEntry lead.length child paused.machine.pc
    let header := (onlineStep P n m 0 T ε G false S ω)^[4*bits+38] s
    let changed : PieceBatch := {batch with erasedRev := id::batch.erasedRev}
    P = replayPre ++ (schedulerFrameReplayCode replayPre.length publish erasePre.length birth).map .core ++ replayPost →
    P = erasePre ++ schedulerEraseCode erasePre.length resumePre.length regs ++ erasePost →
    P = resumePre ++ (resumeDispatchCode resumePre.length (before++target::after)).map .core ++ resumePost →
    (∀ address ∈ before, address < target) →
    P = parkPre ++ (schedulerParkCode parkPre.length regs).map .core ++
      (schedulerReconcileCode (parkPre.length+14*regs.length+24) replayPre.length).map .core ++ parkPost →
    parkPre.length = callback → RegistersSupported regs (activeChildState header.machine 0) →
    (∃ old, ChildInputArrays buffers batch.start.parent.length batch.start.live.length η batch.start.live old) →
    buffers.nr 54 = target → buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19 →
    ChildArray buffers.nm (buffers.nr 19+4) batch.start.parent.length batch.start.parent →
    buffers.nr 19+4+batch.start.parent.length ≤ floor → 3*(ledgerSlots*rowCap+1) < buffers.nr 19 →
    (∀ b ∈ scan.batches,
      3*(ledgerSlots*rowCap+1) < metadataHead (atContext s.machine (ready.pieces.slot b.start.key)) ∧
      metadataHead (atContext s.machine (ready.pieces.slot b.start.key))+9 ≤ buffers.nr 19) →
    (∀ j, 17 ≤ j → j ≤ 20 → 3*(ledgerSlots*rowCap+1) < buffers.nr j ∧
      metadataHead (atContext s.machine (ready.pieces.slot batch.start.key))+9 ≤ buffers.nr j) →
    (∀ mount, SchedulerEraseMountTrace P bits regs.length erasePre.length
        (erasePre.length+(schedulerEraseCode erasePre.length resumePre.length regs).length)
        resumePre.length n m T mount (ready.pieces.slot batch.start.key) ε G S ω s →
      let ticks := ((4*bits+13)+(6+((24+regs.length*(4*bits+11))+(4*bits+13))))+(4*bits+38)
      let delivered := (routed^[ticks] (s,tapes)).1
      delivered.machine.pc = resumePre.length → delivered.done = false → delivered.machine.halted = false →
      delivered.machine.nr 1 = ready.pieces.slot batch.start.key →
      ChildInputArrays delivered.machine batch.start.parent.length batch.start.live.length η batch.start.live ([1,id],[]) →
      virtualStrategy paused.history = ([1,id],[])) →
    ∃ (virtualTicks ticks : ℕ), let t : InteractionState := (routed^[ticks] (s,tapes)).1
      ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan (.eraseEdge batch.start.key id)) rest t,
        let new := next.pieces.paused batch.start.key
        let gap := max (paused.machine.nm 0) (new.machine.nm 0)-min (paused.machine.nm 0) (new.machine.nm 0)
        t.outputs = s.outputs ∧ t.G = s.G ∧ t.work = s.work+ticks ∧
        ticks ≤ schedulerLiveEraseTickLimit bits before.length regs.length virtualTicks gap ∧
        new.machine.nm 0+paused.history.2.2.length ≤ paused.machine.nm 0+new.history.2.2.length ∧
        Nonempty (SchedulerSamplerCheckpoint strength η changed virtualStrategy virtualTape new) ∧
        next.pieces.slot = ready.pieces.slot ∧ t.machine.nr 59 = s.machine.nr 59 ∧
        (∀ other, other ≠ batch.start.key → next.pieces.paused other = ready.pieces.paused other) ∧
        new.work = paused.work+(virtualTicks+1) ∧ new.outputs.length = paused.outputs.length+1 ∧
        new.machine.nm 0 ≤ paused.machine.nm 0+virtualTicks ∧
        paused.machine.nm 0 ≤ new.machine.nm 0+2*(virtualTicks+1) ∧
        (routed^[ticks] (s,tapes)).2 = Function.update tapes ⟨ready.pieces.slot batch.start.key,tapeFit⟩
          (fun i => virtualTape (new.history.2.2.length+i)) ∧
        SchedulerPrivateTransition s.machine t.machine (ready.pieces.slot batch.start.key) ∧
        SchedulerPrivateArrays (3*(ledgerSlots*rowCap+1)) ((ready.pieces.buffers batch.start.key).nr 19)
          (ready.pieces.slot batch.start.key) s.machine t.machine ∧
          SchedulerEraseArrayFrame (3*(ledgerSlots*rowCap+1)) ((ready.pieces.buffers batch.start.key).nr 19)
            (ready.pieces.slot batch.start.key) s.machine t.machine ∧
        (∀ (full : Fin (slots+1) → BucketTape) (seen : Fin (slots+1) → ℕ), unreadActivationTapes full seen = tapes →
          let slot := (⟨ready.pieces.slot batch.start.key,tapeFit⟩ : Fin (slots+1))
          let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
          counter^[ticks] (s,seen) =
            (t,Function.update seen slot (seen slot+(new.history.2.2.length-paused.history.2.2.length)))) ∧
        SchedulerParkedEraseInput child lead.length η batch id paused new buffers (next.pieces.buffers batch.start.key) ∧
        (∃ (mount : ℕ), SchedulerEraseMountTrace P bits regs.length erasePre.length
          (erasePre.length+(schedulerEraseCode erasePre.length resumePre.length regs).length)
          resumePre.length n m T mount (ready.pieces.slot batch.start.key) ε G S ω s ∧
          Nonempty (SchedulerChildVisit P (fun (i : ℕ) => ((routed^[i]) (s,tapes)).1) mount callback lead.length
          (schedulerChildEntry lead.length child child.length) (ready.pieces.slot batch.start.key) ticks
          (schedulerCallbackEnd parkPre.length replayPre.length regs))))

abbrev scheduler_mounted_edit_proposition : Prop :=
  scheduler_mounted_edit_proposition_1 ∧ scheduler_mounted_edit_proposition_2 ∧ scheduler_mounted_edit_proposition_3 ∧ scheduler_mounted_edit_proposition_4 ∧ scheduler_mounted_edit_proposition_5 ∧ scheduler_mounted_edit_proposition_6 ∧ scheduler_mounted_edit_proposition_7 ∧ scheduler_mounted_edit_proposition_8 ∧ scheduler_mounted_edit_proposition_9 ∧ scheduler_mounted_edit_proposition_10 ∧ scheduler_mounted_edit_proposition_11 ∧ scheduler_mounted_edit_proposition_12 ∧ scheduler_mounted_edit_proposition_13 ∧ scheduler_mounted_edit_proposition_14 ∧ scheduler_mounted_edit_proposition_15 ∧ scheduler_mounted_edit_proposition_16

end AdaptiveRefresh.Main.Reduction
end


