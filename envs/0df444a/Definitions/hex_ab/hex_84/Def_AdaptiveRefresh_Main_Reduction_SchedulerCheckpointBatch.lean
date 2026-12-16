-- Prove2me | Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T16:59:22.717487+00:00
-- url     : https://prove2.me/theorems/ab847700-0504-5dfd-86ae-faeb213654e6
-- title:
--   Scheduler checkpoints for source reports and live sampler activations
-- statement:
--   Record the parked source, saved sampler states, live ledger, and output observations.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
import Definitions.hex_dd.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs
import Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
import Definitions.hex_ea.hex_82.Def_AdaptiveRefresh_Main_Reduction_SchedulerActivationLaw
import Definitions.hex_ac.hex_1e.Def_AdaptiveRefresh_Main_Reduction_SchedulerYieldGuards
import Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
import Definitions.hex_db.hex_0a.Def_AdaptiveRefresh_Main_Reduction_SchedulerSamplerLifetime
import Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
import Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints
import Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
import Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization
import Definitions.hex_68.hex_de.Def_AdaptiveRefresh_Main_Reduction_SchedulerRootReportRestore
import Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
import Definitions.hex_29.hex_28.Def_AdaptiveRefresh_Main_Reduction_SchedulerCosts
import Definitions.hex_a0.hex_8f.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildInputs
import Definitions.hex_d5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerControl
import Definitions.hex_af.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDrawLaw
import Definitions.hex_8a.hex_ff.Def_AdaptiveRefresh_Main_Reduction_SchedulerProbabilityBatch

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def bernsteinRootInputEnd (buffer : ArithmeticState) (j : ℕ) : ℕ :=
  buffer.nr j + if j ≤ 18 then buffer.nr (j+4) else if j = 19 then 4 else 1

structure BernsteinRootReservation (buffer : ArithmeticState) (cursor : ℕ) : Prop where
  ends : ∀ j, 17 ≤ j → j ≤ 20 → bernsteinRootInputEnd buffer j ≤ cursor
  updateNatLength : buffer.nr 23 ≤ 4
  updateRealLength : buffer.nr 24 ≤ 1

structure BernsteinRootBuffers (decomposer : OnlineProgram) (entry : ℕ) (regs : List (Bool × ℕ))
    (n m : ℕ) (φ : ℝ) (G : Graph) (machine : ArithmeticState) (root : ArithmeticState) where
  buffer : ArithmeticState
  oldMessage : EncodedUpdate
  parked : StoredChild regs (atContext machine 1) root
  input : ChildInputArrays buffer n m φ G oldMessage
  nativePC : buffer.nr 54 = schedulerChildEntry entry decomposer root.pc
  naturalBank : buffer.nm = machine.nm
  realBank : buffer.rm = machine.rm
  floor : buffer.nr 56 = machine.nr 56
  descriptor : ∀ j : Fin 9, machine.nm (metadataHead (atContext machine 1)+j.val) =
    buffer.nr (childMetadataRegisters[j.val]'j.isLt)
  arraysNat : buffer.nr 17+buffer.nr 21 ≤ buffer.nr 19
  arraysReal : buffer.nr 18+buffer.nr 22 ≤ buffer.nr 20
  updateNat : buffer.nr 19+4 ≤ buffer.nr 56
  updateReal : buffer.nr 20+1 ≤ buffer.nr 56

structure BernsteinSourceYield (P : OnlineProgram) (n m T : ℕ) (φ : ℝ) (G : Graph)
    (strategy : Strategy) (tape : BucketTape) (parked : InteractionState) where
  tick : ℕ
  live : let before := interaction P n m 0 T φ G false strategy tape tick
    before.done = false ∧ before.machine.halted = false ∧ P[before.machine.pc]? = some .yield
  parkedState : let before := interaction P n m 0 T φ G false strategy tape tick
    parked = pausedYield P n m 0 T φ G false tape before

structure BernsteinSourceContinuation (decomposer : OnlineProgram) (n m T : ℕ) (C φ : ℝ)
    (G : Graph) (strategy : Strategy) (tape : BucketTape) (root : InteractionState)
    (pieces : List PieceBatch) where
  finish : ℕ
  remaining : List Snapshot
  outputs : (interaction decomposer n m 0 T φ G false strategy tape finish).outputs = root.outputs++remaining
  certified : ValidDecompositionTrace C φ n m (pieces.map PieceBatch.checkpoint) remaining
  terminal : (interaction decomposer n m 0 T φ G false strategy tape finish).done = true ∨
    ¬ UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape finish).G

def BernsteinSourceContinuation.first
    {decomposer : OnlineProgram} {n m T finish : ℕ} {C φ : ℝ} {G : Graph}
    {strategy : Strategy} {tape : BucketTape} {root : InteractionState} {first : Snapshot} {later : List Snapshot}
    {pieces : List PieceBatch}
    (published : root.outputs = [first])
    (trace : (interaction decomposer n m 0 T φ G false strategy tape finish).outputs = first::later)
    (certified : ValidDecompositionTrace C φ n m (pieces.map PieceBatch.checkpoint) later)
    (terminal : (interaction decomposer n m 0 T φ G false strategy tape finish).done = true ∨
      ¬ UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape finish).G) :
    BernsteinSourceContinuation decomposer n m T C φ G strategy tape root pieces :=
  ⟨finish,later,by simpa [published] using trace,certified,terminal⟩

def BernsteinSourceContinuation.advance
    {decomposer : OnlineProgram} {n m T : ℕ} {C φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root next : InteractionState} {pieces nextPieces : List PieceBatch} {frame : Snapshot} {later : List Snapshot}
    (prior : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root pieces)
    (hasFrame : prior.remaining = frame::later) (published : next.outputs = root.outputs++[frame])
    (certified : ValidDecompositionTrace C φ n m (nextPieces.map PieceBatch.checkpoint) later) :
    BernsteinSourceContinuation decomposer n m T C φ G strategy tape next nextPieces :=
  ⟨prior.finish,later,by simpa only [published,List.append_assoc,List.singleton_append,hasFrame] using prior.outputs,
    certified,prior.terminal⟩

def BernsteinRootBuffers.rebase
    {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m : ℕ}
    {φ : ℝ} {G : Graph} {s t root : ArithmeticState}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G s root)
    (floor : t.nr 56 = s.nr 56)
    (parked : StoredChild regs (atContext t 1) root)
    (preserved : ∀ j : Fin 9, t.nm (metadataHead (atContext t 1)+j.val) =
      s.nm (metadataHead (atContext s 1)+j.val))
    (input : ChildInputArrays {saved.buffer with nm := t.nm,rm := t.rm} n m φ G saved.oldMessage) :
    BernsteinRootBuffers decomposer entry regs n m φ G t root where
  buffer := {saved.buffer with nm := t.nm,rm := t.rm}
  oldMessage := saved.oldMessage
  parked := parked
  input := input
  nativePC := saved.nativePC
  naturalBank := rfl
  realBank := rfl
  floor := saved.floor.trans floor.symm
  descriptor := fun j => (preserved j).trans (saved.descriptor j)
  arraysNat := saved.arraysNat
  arraysReal := saved.arraysReal
  updateNat := saved.updateNat
  updateReal := saved.updateReal

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1350000
open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

def BernsteinSamplerArchive (strength maxBirth slots : ℕ) (B : ResourceBounds) (η : ℝ)
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (ledger : SchedulerLiveLedger regs batches s) (unread : Fin (slots+1) → BucketTape)
    (authority : Option (ℕ → Strategy → BucketTape → Prop) := none) : Prop :=
  ∀ b ∈ batches, ∃ fit : ledger.slot b.start.key < slots+1,
    ∃ saved : BernsteinLiveSampler strength maxBirth B η b (ledger.paused b.start.key),
      let shifted := unread ⟨ledger.slot b.start.key,fit⟩ =
        (fun i => saved.tape ((ledger.paused b.start.key).history.2.2.length+i))
      match authority with
      | none => shifted
      | some valid => shifted ∧ valid (ledger.slot b.start.key) saved.strategy saved.tape

structure BernsteinPublishReady (pre child : OnlineProgram) (regs : List (Bool × ℕ))
    (C φ ε A : ℝ) (B : ResourceBounds) (n m maxBirth : ℕ) (s : InteractionState) where
  pieces : List PieceBatch
  samplers : List PieceBatch
  ledger : SchedulerLiveLedger regs samplers s.machine
  related : List.Forall₂ SamplerMatchesPiece pieces samplers
  pc : s.machine.pc = pre.length
  live : s.machine.halted = false
  running : s.done = false
  valid : ValidGraph n s.G
  capacity : s.G.length ≤ m
  unit : UnweightedInput s.G
  decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint)
  checkpoint : ∀ b ∈ samplers, Nonempty (ChildCheckpoint child B maxBirth (ε*φ^5/(2*C^2))
    b.checkpoint (readOutput (ledger.paused b.start.key).machine))
  uniformSize : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
open private capacityLogFactor additiveScaleConstant from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

namespace AdaptiveRefresh.Main.Reduction

noncomputable def bernsteinResourceBounds (C K sizeRate initRate workRate decompositionRate : ℝ)
    (initLog workLog : ℕ) : ResourceBounds where
  sizeConstant := sizeRate*C*(additiveScaleConstant C K)^2
  sizeLogExponent := 47
  sizeAccuracyExponent := 2
  initConstant := initRate
  initLogExponent := initLog
  initAccuracyExponent := 4
  updateConstant := workRate*(2*decompositionRate+1)
  updateLogExponent := 19+workLog
  updateAccuracyExponent := 4

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open VehicleRoutingSurvey.Routing Classical

namespace AdaptiveRefresh.Main.Reduction

structure BernsteinReplayEdits (scan : FrameScanState) (suffix : List PieceEdit) (final : List PieceBatch) where
  logical : List PieceBatch
  identity : scan = ⟨frameRecordCount suffix,fun key => lastRemovalRank key suffix,
    survivingOldBatches suffix logical⟩
  pending : applyPieceEdits (logical.map PieceBatch.checkpoint) suffix = some (final.map PieceBatch.checkpoint)
  finish : suffix.foldl advancePieceBatches logical = final

structure SchedulerPrivateTransition (s t : ArithmeticState) (selected : ℕ) : Prop where
  width : t.nr 2 = s.nr 2
  offset : t.nr 56 = s.nr 56
  others : ∀ ctx < 2^s.nr 2, 0 < ctx → ctx ≠ selected → ∀ i,
    contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
    contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i

structure SchedulerPrivateArrays (lower upper selected : ℕ) (s t : ArithmeticState) (allocation : ℕ := 0) : Prop where
  metadata : t.nr 57 = s.nr 57
  logStride : t.nr 41 = s.nr 41
  initializeTag : t.nr 63 = s.nr 63
  base : t.nr 58 = s.nr 58+allocation
  unchanged : ∀ i, lower < i → i < upper → i < s.nr 56 →
    (i < metadataHead (atContext s selected) ∨ metadataHead (atContext s selected)+9 ≤ i) →
    t.nm i = s.nm i ∧ t.rm i = s.rm i
  calibration : SchedulerCalibrationFrame s t

def SchedulerEraseArrayFrame (lower updateBase selected : ℕ) (s t : ArithmeticState) : Prop :=
  ∀ i, lower < i → i < s.nr 56 → (i < updateBase ∨ updateBase+2 ≤ i) →
    (i < metadataHead (atContext s selected) ∨ metadataHead (atContext s selected)+9 ≤ i) →
    t.nm i = s.nm i ∧ t.rm i = s.rm i

structure BernsteinReplayMemory (initial : Bool) (limit : ℕ) (origin s : ArithmeticState) : Prop where
  width : s.nr 2 = origin.nr 2
  offset : s.nr 56 = origin.nr 56
  limitFits : limit ≤ 2^s.nr 2-1
  allocation : 2 ≤ s.nr 59 ∧ s.nr 59 ≤ limit
  root : if initial then SchedulerSavedInitialReport origin s else
    contextBankView s.nm (origin.nr 56) (origin.nr 2) 1 = contextBankView origin.nm (origin.nr 56) (origin.nr 2) 1 ∧
    contextBankView s.rm (origin.nr 56) (origin.nr 2) 1 = contextBankView origin.rm (origin.nr 56) (origin.nr 2) 1
  fresh : ∀ ctx < limit, s.nr 59 ≤ ctx → ∀ i,
    contextBankView s.nm (s.nr 56) (s.nr 2) ctx i = 0 ∧ contextBankView s.rm (s.nr 56) (s.nr 2) ctx i = 0

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure BernsteinDeletionReceipt (old next : InteractionState) (callbackRate ticks : ℕ) : Prop where
  native : old.work ≤ next.work
  ordinal : next.outputs.length = old.outputs.length+1
  growth : next.machine.nm 0 ≤ old.machine.nm 0+(next.work-old.work)
  shrink : old.machine.nm 0 ≤ next.machine.nm 0+2*(next.work-old.work)
  physical : ticks ≤ callbackRate*((next.work-old.work)+1+
    (max (old.machine.nm 0) (next.machine.nm 0)-min (old.machine.nm 0) (next.machine.nm 0)))

structure BernsteinLifetimeCost {strength maxBirth : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState}
    (sampler : BernsteinLiveSampler strength maxBirth B η batch paused) (callbackRate : ℕ)
    (entry : ChildWorkAccount) where
  total : BernsteinSamplerWork sampler callbackRate
  records : total.updates.toWorkAccount entry.creationRecords entry.startupWork = entry

def BernsteinLifetimeAccounts
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (ledger : SchedulerLiveLedger regs batches s) (accounts : List ChildWorkAccount)
    (strength maxBirth callbackRate : ℕ) (B : ResourceBounds) (η : ℝ)
    (Authorized : ℕ → Strategy → BucketTape → Prop) : Prop :=
  ∀ b ∈ batches, ∀ actual : BernsteinLiveSampler strength maxBirth B η b (ledger.paused b.start.key),
    Authorized (ledger.slot b.start.key) actual.strategy actual.tape →
    ∃ entry, accounts[s.nr 59-1-ledger.slot b.start.key]? = some entry ∧
      Nonempty (BernsteinLifetimeCost actual callbackRate entry)

def BernsteinLifetimeCost.change_run
    {strength maxBirth callbackRate : ℕ} {B : ResourceBounds} {η : ℝ}
    {b : PieceBatch} {paused : InteractionState} {entry : ChildWorkAccount}
    {a b' : BernsteinLiveSampler strength maxBirth B η b paused}
    (cost : BernsteinLifetimeCost a callbackRate entry)
    (strategy : b'.strategy = a.strategy) (tape : b'.tape = a.tape) :
    BernsteinLifetimeCost b' callbackRate entry where
  total := ⟨cost.total.birth,cost.total.birthTick,by simpa only [strategy,tape] using cost.total.firstOutput,
    cost.total.updates,cost.total.elapsed,cost.total.count⟩
  records := cost.records

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure BernsteinSamplerInput
    (child : OnlineProgram) (entry bits floor limit maxBirth : ℕ) (η : ℝ)
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (ledger : SchedulerLiveLedger regs batches s) (b : PieceBatch) : Prop where
  input : ∃ message, ChildInputArrays (ledger.buffers b.start.key) b.start.parent.length
    b.start.live.length η b.start.live message
  resumePC : (ledger.buffers b.start.key).nr 54 =
    schedulerChildEntry entry child (ledger.paused b.start.key).machine.pc
  nativeFits : (ledger.paused b.start.key).machine.pc ≤ child.length
  inputsBeforeUpdate : (ledger.buffers b.start.key).nr 17+(ledger.buffers b.start.key).nr 21 ≤
    (ledger.buffers b.start.key).nr 19
  labels : ChildArray (ledger.buffers b.start.key).nm ((ledger.buffers b.start.key).nr 19+4)
    b.start.parent.length b.start.parent
  labelEnd : (ledger.buffers b.start.key).nr 19+4+b.start.parent.length ≤ floor
  updateBase : 18*2^bits ≤ (ledger.buffers b.start.key).nr 19
  labelAllocated : (ledger.buffers b.start.key).nr 19+4+b.start.parent.length ≤ s.nr 58

def BernsteinSamplerGeometry
    (child : OnlineProgram) (entry bits floor limit maxBirth : ℕ) (η : ℝ)
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (ledger : SchedulerLiveLedger regs batches s) : Prop :=
  ∀ b ∈ batches, BernsteinSamplerInput child entry bits floor limit maxBirth η ledger b

structure BernsteinSamplerArena
    (physicalFloor : ℕ) (rootBuffer : ArithmeticState)
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (ledger : SchedulerLiveLedger regs batches s) where
  lower : ℕ → ℕ
  upper : ℕ → ℕ
  inside : ∀ b ∈ batches,
    let buffer := ledger.buffers b.start.key
    (∀ j, 17 ≤ j → j ≤ 20 → lower b.start.key ≤ buffer.nr j ∧
      buffer.nr j+buffer.nr (j+4) ≤ upper b.start.key) ∧ upper b.start.key ≤ s.nr 58 ∧ upper b.start.key ≤ physicalFloor
  labelRoom : ∀ b ∈ batches, (ledger.buffers b.start.key).nr 19+4+b.start.parent.length ≤ upper b.start.key
  rootReserved : ∀ j, 17 ≤ j → j ≤ 20 → bernsteinRootInputEnd rootBuffer j ≤ s.nr 58
  reservedBefore : ∀ b ∈ batches, ∀ j, 17 ≤ j → j ≤ 20 →
    bernsteinRootInputEnd rootBuffer j ≤ lower b.start.key
  disjoint : ∀ a ∈ batches, ∀ b ∈ batches, ledger.slot a.start.key < ledger.slot b.start.key →
    upper a.start.key ≤ lower b.start.key

def BernsteinSamplerArena.empty
    {physicalFloor : ℕ} {rootBuffer : ArithmeticState} {regs : List (Bool × ℕ)} {s : ArithmeticState}
    (ledger : SchedulerLiveLedger regs [] s)
    (reservation : BernsteinRootReservation rootBuffer (s.nr 58)) :
    BernsteinSamplerArena physicalFloor rootBuffer ledger where
  lower := fun _ => 0
  upper := fun _ => 0
  inside := fun b member => (List.not_mem_nil member).elim
  labelRoom := fun b member => (List.not_mem_nil member).elim
  rootReserved := reservation.ends
  reservedBefore := fun b member => (List.not_mem_nil member).elim
  disjoint := fun a member => (List.not_mem_nil member).elim

def BernsteinSamplerArena.rebind_root_ranges
    {physicalFloor : ℕ} {beforeRoot afterRoot : ArithmeticState} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s : ArithmeticState} {ledger : SchedulerLiveLedger regs batches s}
    (arena : BernsteinSamplerArena physicalFloor beforeRoot ledger)
    (registers : ∀ j, 17 ≤ j → j ≤ 22 → afterRoot.nr j = beforeRoot.nr j) :
    BernsteinSamplerArena physicalFloor afterRoot ledger where
  lower := arena.lower
  upper := arena.upper
  inside := arena.inside
  labelRoom := arena.labelRoom
  rootReserved := by
    intro j lo hi
    have same : bernsteinRootInputEnd afterRoot j = bernsteinRootInputEnd beforeRoot j := by
      unfold bernsteinRootInputEnd
      by_cases first : j ≤ 18
      · simp only [first, if_true]
        rw [registers j lo (by omega), registers (j+4) (by omega) (by omega)]
      · simp only [first, if_false]
        rw [registers j lo (by omega)]
    rw [same]
    exact arena.rootReserved j lo hi
  reservedBefore := by
    intro b member j lo hi
    have same : bernsteinRootInputEnd afterRoot j = bernsteinRootInputEnd beforeRoot j := by
      unfold bernsteinRootInputEnd
      by_cases first : j ≤ 18
      · simp only [first, if_true]
        rw [registers j lo (by omega), registers (j+4) (by omega) (by omega)]
      · simp only [first, if_false]
        rw [registers j lo (by omega)]
    rw [same]
    exact arena.reservedBefore b member j lo hi
  disjoint := arena.disjoint

def BernsteinSamplerArena.rebind_root
    {physicalFloor : ℕ} {beforeRoot afterRoot : ArithmeticState} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s : ArithmeticState} {ledger : SchedulerLiveLedger regs batches s}
    (arena : BernsteinSamplerArena physicalFloor beforeRoot ledger)
    (registers : afterRoot.nr = beforeRoot.nr) : BernsteinSamplerArena physicalFloor afterRoot ledger :=
  arena.rebind_root_ranges (fun j _ _ => congrFun registers j)

def BernsteinSamplerArena.retain_resized
    {physicalFloor : ℕ} {rootBuffer : ArithmeticState} {regs : List (Bool × ℕ)}
    {before after : List PieceBatch} {s t : ArithmeticState}
    {prior : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    (arena : BernsteinSamplerArena physicalFloor rootBuffer prior)
    (cursor : s.nr 58 ≤ t.nr 58)
    (retained : ∀ b ∈ after, ∃ a ∈ before, b.start.key = a.start.key ∧
      next.slot b.start.key = prior.slot a.start.key ∧
      b.start.parent = a.start.parent ∧
      (∀ j, 17 ≤ j → j ≤ 20 → (next.buffers b.start.key).nr j = (prior.buffers a.start.key).nr j) ∧
      (∀ j, 17 ≤ j → j ≤ 20 → (next.buffers b.start.key).nr j+(next.buffers b.start.key).nr (j+4) ≤
        arena.upper a.start.key)) :
    BernsteinSamplerArena physicalFloor rootBuffer next where
  lower := arena.lower
  upper := arena.upper
  inside := by
    intro b member
    obtain ⟨a,was,key,_,_,registers,ends⟩ := retained b member
    obtain ⟨bounds,allocated,floor⟩ := arena.inside a was
    refine ⟨?_,?_,?_⟩
    · intro j lo hi
      exact ⟨by rw [registers j lo hi,key]; exact (bounds j lo hi).1,
        (ends j lo hi).trans_eq (congrArg arena.upper key).symm⟩
    · rw [key]
      exact allocated.trans cursor
    · rwa [key]
  labelRoom := by
    intro b member
    obtain ⟨a,was,key,_,parents,registers,_⟩ := retained b member
    rw [registers 19 (by decide) (by decide),parents,key]
    exact arena.labelRoom a was
  rootReserved := fun j lo hi => (arena.rootReserved j lo hi).trans cursor
  reservedBefore := by
    intro b member j lo hi
    obtain ⟨a,was,key,_,_,_,_⟩ := retained b member
    rw [key]
    exact arena.reservedBefore a was j lo hi
  disjoint := by
    intro a ha b hb slots
    obtain ⟨oldA,oldHA,keyA,slotA,_,_,_⟩ := retained a ha
    obtain ⟨oldB,oldHB,keyB,slotB,_,_,_⟩ := retained b hb
    rw [slotA,slotB] at slots
    rw [keyA,keyB]
    exact arena.disjoint oldA oldHA oldB oldHB slots

def BernsteinSamplerArena.retain
    {physicalFloor : ℕ} {rootBuffer : ArithmeticState} {regs : List (Bool × ℕ)}
    {before after : List PieceBatch} {s t : ArithmeticState}
    {prior : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    (arena : BernsteinSamplerArena physicalFloor rootBuffer prior)
    (cursor : s.nr 58 ≤ t.nr 58)
    (retained : ∀ b ∈ after, ∃ a ∈ before, b.start.key = a.start.key ∧
      next.slot b.start.key = prior.slot a.start.key ∧
      b.start.parent = a.start.parent ∧
      ∀ j, 17 ≤ j → j ≤ 24 → (next.buffers b.start.key).nr j = (prior.buffers a.start.key).nr j) :
    BernsteinSamplerArena physicalFloor rootBuffer next :=
  arena.retain_resized cursor fun b hb => by
    obtain ⟨a,ha,key,slot,parents,regsAt⟩ := retained b hb
    refine ⟨a,ha,key,slot,parents,fun j lo hi => regsAt j lo (by omega),?_⟩
    intro j lo hi
    rw [regsAt j lo (by omega),regsAt (j+4) (by omega) (by omega)]
    exact ((arena.inside a ha).1 j lo hi).2

def BernsteinSamplerArena.append_birth
    {physicalFloor : ℕ} {rootBuffer : ArithmeticState} {regs : List (Bool × ℕ)}
    {before after : List PieceBatch} {s t : ArithmeticState}
    {prior : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    (arena : BernsteinSamplerArena physicalFloor rootBuffer prior)
    (new : PieceBatch)
    (cursor : s.nr 58 ≤ t.nr 58) (floor : t.nr 58 ≤ physicalFloor)
    (issued : next.slot new.start.key = s.nr 59)
    (freshBuffers : ∀ j, 17 ≤ j → j ≤ 20 → s.nr 58 ≤ (next.buffers new.start.key).nr j ∧
      (next.buffers new.start.key).nr j+(next.buffers new.start.key).nr (j+4) ≤ t.nr 58)
    (freshMember : new ∈ after)
    (freshLabelRoom : (next.buffers new.start.key).nr 19+4+new.start.parent.length ≤ t.nr 58)
    (retained : ∀ b ∈ after, b.start.key ≠ new.start.key → ∃ a ∈ before, b.start.key = a.start.key ∧
      next.slot b.start.key = prior.slot a.start.key ∧
      b.start.parent = a.start.parent ∧
      ∀ j, 17 ≤ j → j ≤ 24 → (next.buffers b.start.key).nr j = (prior.buffers a.start.key).nr j) :
    BernsteinSamplerArena physicalFloor rootBuffer next where
  lower := Function.update arena.lower new.start.key (s.nr 58)
  upper := Function.update arena.upper new.start.key (t.nr 58)
  inside := by
    intro b hb
    by_cases key : b.start.key = new.start.key
    · simp only [key,Function.update_self]
      exact ⟨freshBuffers,le_rfl,floor⟩
    · obtain ⟨a,ha,same,_,_,registers⟩ := retained b hb key
      obtain ⟨bounds,allocated,below⟩ := arena.inside a ha
      simp only [Function.update_of_ne key]
      refine ⟨?_,?_,?_⟩
      · intro j lo hi
        rw [registers j lo (by omega),registers (j+4) (by omega) (by omega),same]
        exact bounds j lo hi
      · rw [same]
        exact allocated.trans cursor
      · rwa [same]
  labelRoom := by
    intro b hb
    by_cases key : b.start.key = new.start.key
    · have same := List.inj_on_of_nodup_map next.keys hb freshMember key
      subst b
      simpa only [Function.update_self] using freshLabelRoom
    · obtain ⟨a,ha,same,_,parents,regsAt⟩ := retained b hb key
      rw [Function.update_of_ne key,regsAt 19 (by decide) (by decide),parents,same]
      exact arena.labelRoom a ha
  rootReserved := fun j lo hi => (arena.rootReserved j lo hi).trans cursor
  reservedBefore := by
    intro b hb j lo hi
    by_cases newKey : b.start.key = new.start.key
    · simpa only [newKey,Function.update_self] using arena.rootReserved j lo hi
    · obtain ⟨a,ha,key,_⟩ := retained b hb newKey
      rw [Function.update_of_ne newKey,key]
      exact arena.reservedBefore a ha j lo hi
  disjoint := by
    intro a ha b hb order
    by_cases aNew : a.start.key = new.start.key
    · by_cases bNew : b.start.key = new.start.key
      · rw [aNew,bNew] at order
        exact (Nat.lt_irrefl _ order).elim
      · obtain ⟨priorB,priorMember,_,slotB,_⟩ := retained b hb bNew
        rw [aNew,issued,slotB] at order
        exact (Nat.not_lt_of_ge (prior.allocated priorB priorMember).2.le order).elim
    · obtain ⟨priorA,priorMember,keyA,slotA,_⟩ := retained a ha aNew
      by_cases bNew : b.start.key = new.start.key
      · rw [Function.update_of_ne aNew,bNew,Function.update_self,keyA]
        exact (arena.inside priorA priorMember).2.1
      · obtain ⟨priorB,priorMemberB,keyB,slotB,_⟩ := retained b hb bNew
        rw [slotA,slotB] at order
        rw [Function.update_of_ne aNew,Function.update_of_ne bNew,keyA,keyB]
        exact arena.disjoint priorA priorMember priorB priorMemberB order

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

private def publicationSnapshot (s : InteractionState) : Snapshot :=
  ⟨s.G,readOutput s.machine,s.work+1⟩

structure BernsteinAfterPublication (pre : OnlineProgram) (n m : ℕ) (frame : Snapshot)
    (s : InteractionState) : Prop where
  live : s.machine.halted = false
  pc : s.machine.pc = pre.length+1
  valid : ValidGraph n frame.G
  capacity : frame.G.length ≤ m
  unit : UnweightedInput frame.G
  deliver : s.done = false → deliver n m 0 false frame.G s.message = some s.G

def bernsteinReplayExitTicks (s : ArithmeticState) : ℕ :=
  if s.nr 63 = 2 then 6 else
    6+(12*s.nr 2+46+7*(3*s.nm (contextAddress (s.nr 2) (2^s.nr 2-1) (s.nr 56+childDataCell 0))+1))

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

open VehicleRoutingSurvey.Routing Classical

namespace AdaptiveRefresh.Main.Reduction

structure BernsteinPublishedState (decomposer : OnlineProgram) (entry : ℕ) (regs : List (Bool × ℕ))
    (C φ ε : ℝ) (B : ResourceBounds) (slots n m T maxBirth strength : ℕ) (G : Graph)
    (strategy : Strategy) (tape : BucketTape) (prior : Snapshot)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (authority : Option (ℕ → Strategy → BucketTape → Prop) := none) where
  pieces : List PieceBatch
  samplers : List PieceBatch
  root : InteractionState
  ledger : SchedulerLiveLedger regs samplers s.machine
  rootBuffers : BernsteinRootBuffers decomposer entry regs n m φ G s.machine root.machine
  rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root
  rootGraph : root.G = prior.G
  rootCount : root.outputs.length = s.outputs.length
  related : List.Forall₂ SamplerMatchesPiece pieces samplers
  archive : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ledger unread authority
  decomposition : ValidDecomposition C φ n m prior.G (pieces.map PieceBatch.checkpoint)

structure BernsteinPublicCheckpoint (P decomposer : OnlineProgram) (entry : ℕ) (regs : List (Bool × ℕ))
    (C φ ε : ℝ) (B : ResourceBounds) (slots n m T maxBirth strength limit : ℕ)
    (rootRate adminRate birthRate eraseRate : ℕ) (G : Graph) (S strategy : Strategy) (tape : BucketTape)
    (full : Fin (slots+1) → BucketTape) (first prior : Snapshot)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (authority : Option (ℕ → Strategy → BucketTape → Prop)) where
  publication : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
    prior s unread authority
  source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape publication.root publication.pieces
  nativeUnit : ∀ i ≤ publication.rootYield.tick,
    UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G
  nativeFirst : Snapshot
  nativeHead : publication.root.outputs.head? = some nativeFirst
  reached : ∃ time, (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full) = (s,unread)
  memory : BernsteinReplayMemory false limit s.machine s.machine
  initialized : s.machine.nr 63 = 2
  firstWork_le : first.work ≤ s.work
  allocations : s.machine.nr 59 ≤ 2+(publication.root.outputs.map fun frame => frame.H.length).sum
  charge : SchedulerPrefixCharge rootRate adminRate birthRate eraseRate
    ((publication.root.outputs.drop 1).map fun frame => frame.H.length).sum
    (publication.root.work-nativeFirst.work) (s.outputs.length-1) (s.work-first.work)
  accountSlots : charge.accounts.length+2 = s.machine.nr 59

def BernsteinPublicCheckpoint.advance
    {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate duration : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread future : Fin (slots+1) → BucketTape}
    {first prior current sourceFrame : Snapshot} {s t : InteractionState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (old : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    (publication : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
      current t future authority)
    (sameTrace : BernsteinSourceContinuation decomposer n m T C φ G strategy tape publication.root publication.pieces)
    (sourceUnit : ∀ i ≤ publication.rootYield.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (nativeOutput : publication.root.outputs = old.publication.root.outputs++[sourceFrame])
    (execution : (bernsteinRoutedStep slots P n m T ε G S)^[duration] (s,unread) = (t,future))
    (elapsed : s.work ≤ t.work) (memory : BernsteinReplayMemory false limit t.machine t.machine)
    (initialized : t.machine.nr 63 = 2)
    (allocated : t.machine.nr 59 ≤ s.machine.nr 59+sourceFrame.H.length)
    (charge : SchedulerPrefixCharge rootRate adminRate birthRate eraseRate
      ((publication.root.outputs.drop 1).map fun frame => frame.H.length).sum
      (publication.root.work-old.nativeFirst.work) (t.outputs.length-1) (t.work-first.work))
    (accountSlots : charge.accounts.length+2 = t.machine.nr 59) :
    BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first current t future authority where
  publication := publication
  source := sameTrace
  nativeUnit := sourceUnit
  nativeFirst := old.nativeFirst
  nativeHead := by
    have previous := old.nativeHead
    cases h : old.publication.root.outputs with
    | nil => simp [h] at previous
    | cons head rest => simpa [nativeOutput,h] using previous
  reached := by
    obtain ⟨priorTime,priorState⟩ := old.reached
    exact ⟨duration+priorTime,by rw [Function.iterate_add_apply,priorState,execution]⟩
  memory := memory
  initialized := initialized
  firstWork_le := old.firstWork_le.trans elapsed
  allocations := by
    rw [nativeOutput,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    exact allocated.trans (by have := old.allocations; omega)
  charge := charge
  accountSlots := accountSlots

def BernsteinPublicCheckpoint.begin_frame_accounts
    {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority) :
    SchedulerFrameAccounts birthRate eraseRate (state.charge.accounts.map ChildWorkAccount.records).sum
      (state.charge.accounts.map ChildWorkAccount.work).sum 0 0 (s.machine.nr 59) where
  charge := by simpa only [Nat.add_zero] using state.charge.sampler_frame_start
  slots := by simpa [SchedulerPrefixCharge.sampler_frame_start] using state.accountSlots

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure BernsteinLedgerObservation
    (P : OnlineProgram) (slots decomposition piece resume n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    (q : InteractionState) (ledger : SchedulerLiveLedger regs batches q.machine)
    (unread : Fin (slots+1) → BucketTape) where
  time : ℕ
  position : BernsteinCheckpointTime P slots n m T ε G S full time (q,unread)
  live : ∀ b ∈ batches, ∃ slot : Fin (slots+1), slot.val = ledger.slot b.start.key ∧
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot
      (ledger.paused b.start.key).history time
  fresh : ∀ slot : Fin (slots+1), q.machine.nr 59 ≤ slot.val →
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot ([],[],[]) time

def BernsteinPublicObservations
    (P : OnlineProgram) (slots decomposition piece resume n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    (q : InteractionState) (ledger : SchedulerLiveLedger regs batches q.machine)
    (unread : Fin (slots+1) → BucketTape) (root : Fin (slots+1)) (history : History) : Prop :=
  ∃ children : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q ledger unread,
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full root history children.time

structure BernsteinLedgerPublicationMatch
    {regs : List (Bool × ℕ)} {before after : List PieceBatch}
    {s t : ArithmeticState}
    (old : SchedulerLiveLedger regs before s) (next : SchedulerLiveLedger regs after t) : Prop where
  batches : after = before
  parked : ∀ b ∈ before, next.slot b.start.key = old.slot b.start.key ∧
    next.paused b.start.key = old.paused b.start.key

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open VehicleRoutingSurvey.Routing Classical

namespace AdaptiveRefresh.Main.Reduction

def BernsteinUnusedSlot (P : OnlineProgram) (slots entry n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (time : ℕ) : Prop :=
  ∀ i < time, let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
    q ∉ schedulerLiveEntry slots entry slot ∧ (q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot)

structure BernsteinReplayReach (P : OnlineProgram) (slots entry n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape) (time : ℕ)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape) : Prop where
  position : (bernsteinRoutedStep slots P n m T ε G S)^[time]
    (({G := G} : InteractionState),full) = (s,unread)
  unused : ∀ slot : Fin (slots+1), s.machine.nr 59 ≤ slot.val →
    BernsteinUnusedSlot P slots entry n m T ε G S full slot time

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open VehicleRoutingSurvey.Routing Classical

namespace AdaptiveRefresh.Main.Reduction

structure Bernstein59ResumeAnchor
    (P : OnlineProgram) (slots decomposition piece resume n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (slot : Fin (slots+1)) (history : History) (time ticks : ℕ)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape) : Prop where
  physical : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.1 = s
  tapes : unreadActivationTapes full
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2 = unread
  transcript : ∀ i < history.2.2.length, full slot i = replayTape history i
  earlier : ∀ i < time,
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full i).1.1 ∈
      schedulerLiveEntry slots resume slot →
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full i).1.2 slot ≠
      childYieldCount history
  ordinal : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2 slot =
    childYieldCount history
  consumed : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2 slot ≤
    history.2.2.length
  quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume]

def bernsteinSamplerAuthority (P : OnlineProgram) (slots decomposition piece resume n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (slot : ℕ) (strategy : Strategy) (tape : BucketTape) : Prop :=
  ∃ fit : slot < slots+1,
    strategy = schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full ⟨slot,fit⟩ ∧
    tape = full ⟨slot,fit⟩

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open VehicleRoutingSurvey.Routing Classical
open AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

structure SchedulerPrivateVisit (state : ℕ → InteractionState) (mounted callback lo hi slot ticks : ℕ) where
  index : ℕ
  afterMount : mounted ≤ index
  beforeReturn : index ≤ ticks
  callbackPC : (state index).machine.pc = callback
  callbackSlot : (state index).machine.nr 1 = slot
  nativeWindow : ∀ i, mounted ≤ i → i < index → lo ≤ (state i).machine.pc ∧ (state i).machine.pc < hi

structure SchedulerChildVisit (P : OnlineProgram) (state : ℕ → InteractionState)
    (mounted callback lo hi slot ticks callbackEnd : ℕ) extends SchedulerPrivateVisit state mounted callback lo hi slot ticks where
  mountedSlot : (state mounted).machine.nr 1 = slot
  callbackWindow : ∀ i, index ≤ i → i < ticks →
    callback ≤ (state i).machine.pc ∧ (state i).machine.pc < callbackEnd ∧ state i ∉ schedulerDrawStates P ∧
      (callback < (state ticks).machine.pc → index < i → callback < (state i).machine.pc)

end AdaptiveRefresh.Main.Reduction
end


