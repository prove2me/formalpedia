-- Prove2me | Definitions.hex_31.hex_f7.Def_AdaptiveRefresh_Main_Reduction_SchedulerRootUpdate
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerRootUpdate
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-17T00:24:50.603268+00:00
-- url     : https://prove2.me/theorems/31f79fb5-ef91-53f2-8441-a6d8449da0ff
-- title:
--   Installed root execution and update certificates
-- statement:
--   Describe a root callback visit and the exact certified transition to the next update replay.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_4c.hex_50.Def_AdaptiveRefresh_Main_Reduction_SchedulerRootDelivery
import Definitions.hex_24.hex_69.Def_AdaptiveRefresh_Main_Reduction_SchedulerLaterFrame
import Definitions.hex_48.hex_b7.Def_AdaptiveRefresh_Main_Reduction_SchedulerInstalledRunsBatch
import Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure SchedulerRootVisit (state : ℕ → InteractionState)
    (mounted callback lo hi slot ticks : ℕ) (regs : List (Bool × ℕ)) (nativePC : ℕ)
    extends SchedulerPrivateVisit state mounted callback lo hi slot ticks where
  mountedSlot : (state mounted).machine.nr 1 = slot
  callbackLive : (state index).machine.halted = false
  callbackRunning : (state index).done = false
  callbackFits : (state index).machine.nr 1 < 2^(state index).machine.nr 2
  callbackSupported : RegistersSupported regs (activeChildState (state index).machine nativePC)
  callbackMetadata : metadataHead (state index).machine+9 ≤ (state index).machine.nr 56
  callbackClock : regs.length*(4*(state index).machine.nr 2+11)+24+
    (2*(4*(state index).machine.nr 2+6)+8)+3+index = ticks

structure BernsteinRootRunTrace
    (P : OnlineProgram) (slots rootCallback childCallback resume n m T ticks : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (root : Fin (slots+1)) (previous next : History) where
  callbackTick : ℕ
  callbackBeforeReturn : callbackTick < ticks
  callbackPC : (((bernsteinRoutedStep slots P n m T ε G S)^[callbackTick] (s,unread)).1).machine.pc =
    rootCallback
  callbackSlot : (((bernsteinRoutedStep slots P n m T ε G S)^[callbackTick] (s,unread)).1).machine.nr 1 =
    root.val
  noOtherCallback : ∀ i < ticks, i ≠ callbackTick →
    ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1 ∉
      schedulerPauseEvent rootCallback childCallback
  onlyRoot : ∀ i < ticks,
    let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
    (q ∈ schedulerPauseEvent rootCallback childCallback ∨ q ∈ schedulerDrawStates P ∨
      q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) →
      schedulerActiveSlot slots q = root
  afterCallback : ∀ i < ticks, callbackTick < i →
    ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1 ∉ schedulerLiveEntry slots resume root
  draws : ∀ seen, unreadActivationTapes full seen = unread →
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let count := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
    let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    count^[ticks] (s,seen) = (t,Function.update seen root
      (seen root+(next.2.2.length-previous.2.2.length)))

def bernsteinNativeRootUpdateSpec {authority : Option (ℕ → Strategy → BucketTape → Prop)}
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
      strategy root.history = s.message) : Prop :=
    let P := compiledSchedulerChild lead callback decomposer tail
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ch := resumeYield n m 0 T false root s.message
    ∃ native ticks edits nextFrame later,
      let z := (onlineStep decomposer n m 0 T φ G false strategy tape)^[native] ch
      let paused := pausedYield decomposer n m 0 T φ G false tape z
      let report := readOutput paused.machine
      let result := step^[ticks] (s,unread)
      let t := result.1
      ticks ≤ 128*(regs.length+before.length+1)*(s.machine.nr 2+1)*(native+1) ∧
      t.outputs = s.outputs ∧ t.G = s.G ∧ t.work = s.work+ticks ∧
      paused.outputs = root.outputs++[nextFrame] ∧ nextFrame = ⟨s.G,report,z.work+1⟩ ∧
      result.2 = Function.update unread ⟨1,by omega⟩ (fun i => tape (z.history.2.2.length+i)) ∧
      ∃ ready : SchedulerPassInvariant regs scan paused.machine.pc (s.machine.nr 2) 1 (s.machine.nr 56) report
            ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits t,
        (∃ saved : BernsteinRootBuffers decomposer lead.length regs n m φ G t.machine paused.machine,
          (∀ j, 17 ≤ j → j ≤ 22 → saved.buffer.nr j = cursor.buffer.nr j) ∧
           saved.buffer.nr 23 ≤ 4 ∧ saved.buffer.nr 24 ≤ 1) ∧
        (∃ nextSource : BernsteinSourceYield decomposer n m T φ G strategy tape paused,
          nextSource.tick = native+(source.tick+1)) ∧
        BernsteinSamplerArchive strength maxBirth slots B η ready.pieces result.2 authority ∧
        BernsteinReplayMemory false limit t.machine t.machine ∧
        (∀ j, j ∈ ([38,41,57,58,59,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
        t.machine.nr 61 = 2*2^s.machine.nr 2 ∧
        (∀ i < s.machine.nr 56,
          (i < metadataHead (atContext s.machine 1) ∨ metadataHead (atContext s.machine 1)+9 ≤ i) →
          (i < cursor.buffer.nr 19 ∨ cursor.buffer.nr 19+4 ≤ i) → i ≠ cursor.buffer.nr 20 →
          t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
        decodeEdits report.length report = some edits ∧
        applyPieceEdits (batches.map PieceBatch.checkpoint) edits =
          some ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint) ∧
        ValidDecomposition C φ n m s.G ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) ∧
        ValidDecompositionTrace C φ n m ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) later ∧
        List.Forall₂ SamplerMatchesPiece (edits.foldl advancePieceBatches pieces) (edits.foldl advancePieceBatches batches) ∧
        sourcePath.remaining = nextFrame::later ∧
        strategy root.history = s.message ∧ paused.work = root.work+(native+1) ∧
        (∀ j ≤ native+(source.tick+1), UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape j).G) ∧
        Nonempty (BernsteinSourceContinuation decomposer n m T C φ G strategy tape paused
          (edits.foldl advancePieceBatches pieces)) ∧
        (∀ full seen, unreadActivationTapes full seen = unread →
          let advance q x := onlineStep (compiledSchedulerChild lead callback decomposer tail)
            n m 0 T ε G false S (fun _ => x) q
          let counter := routedReadStep (schedulerDrawStates (compiledSchedulerChild lead callback decomposer tail))
            (schedulerActiveSlot slots) advance full
          let slot : Fin (slots+1) := ⟨1,by omega⟩
          counter^[ticks] (s,seen) = (t,Function.update seen slot
            (seen slot+(paused.history.2.2.length-root.history.2.2.length)))) ∧
        Nonempty (SchedulerRootVisit (fun i => ((step^[i]) (s,unread)).1)
          ((2*before.length+3)+(3+((if add then 41 else 24)+(24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))))
          callback lead.length (schedulerChildEntry lead.length decomposer decomposer.length) 1 ticks regs paused.machine.pc) ∧
        paused.G = s.G ∧ ready.pieces.slot = ledger.slot ∧ ready.pieces.paused = ledger.paused ∧
        t.machine.rr 62 = s.machine.rr 62

end AdaptiveRefresh.Main.Reduction


