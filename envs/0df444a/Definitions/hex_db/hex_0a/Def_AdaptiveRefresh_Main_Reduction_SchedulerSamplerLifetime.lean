-- Prove2me | Definitions.hex_db.hex_0a.Def_AdaptiveRefresh_Main_Reduction_SchedulerSamplerLifetime
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerSamplerLifetime
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T13:01:08.535399+00:00
-- url     : https://prove2.me/theorems/db0a4b2e-0b33-5c5b-9c90-229a51ea60d3
-- title:
--   Per-sampler lifetime checkpoints and work accounts
-- statement:
--   Track the child's original graph, tape, strategy, saved output, and work from its birth until retirement.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_15.hex_67.Def_AdaptiveRefresh_Main_Reduction_SchedulerSamplerConfiguration
import Definitions.hex_ea.hex_82.Def_AdaptiveRefresh_Main_Reduction_SchedulerActivationLaw
import Definitions.hex_29.hex_28.Def_AdaptiveRefresh_Main_Reduction_SchedulerCosts
import Definitions.hex_ac.hex_1e.Def_AdaptiveRefresh_Main_Reduction_SchedulerYieldGuards
import Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1150000
open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

structure SchedulerSamplerCheckpoint (strength : ℕ) (η : ℝ) (b : PieceBatch)
    (S : Strategy) (ω : BucketTape) (paused : InteractionState) where
  tick : ℕ
  live : let v := (interaction (sampledRefreshProgram strength) b.start.parent.length
      b.start.live.length 0 b.start.live.length η b.start.live true S ω tick)
    v.done = false ∧ v.machine.halted = false ∧ (sampledRefreshProgram strength)[v.machine.pc]? = some .yield
  saved : let v := (interaction (sampledRefreshProgram strength) b.start.parent.length
      b.start.live.length 0 b.start.live.length η b.start.live true S ω tick)
    paused = supplyRealParameter 2000 (10000*strength : ℕ) (supplyRealParameter 2001 0
      (pausedYield (sampledRefreshProgram strength) b.start.parent.length b.start.live.length 0 b.start.live.length
        η b.start.live true ω v))

structure BernsteinLiveSampler (strength maxBirth : ℕ) (B : ResourceBounds) (η : ℝ)
    (batch : PieceBatch) (paused : InteractionState) where
  strategy : Strategy
  tape : BucketTape
  saved : SchedulerSamplerCheckpoint strength η batch strategy tape paused
  born : batch.start.live = batch.checkpoint.birth
  labels : batch.start.parent = batch.checkpoint.parent
  capacity : batch.start.live.length ≤ maxBirth
  validBirth : ValidGraph batch.start.parent.length batch.start.live
  unitBirth : UnweightedInput batch.start.live
  unitTape : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1
  ordinal : paused.outputs.length = batch.erasedRev.length+1
  remaining : batch.checkpoint.live.length+batch.erasedRev.length = batch.start.live.length
  success : Successful (sampledRefreshProgram strength) B batch.start.parent.length batch.start.live.length 0
    batch.start.live.length η batch.start.live true strategy
    (fun live H => opNorm (laplacian batch.start.parent.length H-laplacian batch.start.parent.length live) ≤
      η*initialMaxDegree batch.start.parent.length batch.start.live) tape

structure BernsteinSamplerWork {strength maxBirth : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η batch paused) (callbackRate : ℕ) where
  birth : Snapshot
  birthTick : ℕ
  firstOutput : (interaction (sampledRefreshProgram strength) batch.start.parent.length batch.start.live.length
    0 batch.start.live.length η batch.start.live true actual.strategy actual.tape birthTick).outputs[0]? = some birth
  updates : ChildDeletionCharge callbackRate
  elapsed : paused.work = birth.work+updates.virtual
  count : paused.outputs.length = updates.deletions+1

def BernsteinSamplerWork.erase {strength maxBirth callbackRate id : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused next : InteractionState}
    {actual : BernsteinLiveSampler strength maxBirth B η batch paused}
    {later : BernsteinLiveSampler strength maxBirth B η {batch with erasedRev := id::batch.erasedRev} next}
    (work : BernsteinSamplerWork actual callbackRate)
    (sameStrategy : later.strategy = actual.strategy) (sameTape : later.tape = actual.tape)
    (virtualTicks physicalTicks : ℕ)
    (elapsed : next.work = paused.work+virtualTicks)
    (published : next.outputs.length = paused.outputs.length+1)
    (growth : next.machine.nm 0 ≤ paused.machine.nm 0+virtualTicks)
    (shrink : paused.machine.nm 0 ≤ next.machine.nm 0+2*virtualTicks)
    (callback : physicalTicks ≤ callbackRate*(virtualTicks+
      (max (paused.machine.nm 0) (next.machine.nm 0)-min (paused.machine.nm 0) (next.machine.nm 0))+1)) :
    BernsteinSamplerWork later callbackRate where
  birth := work.birth
  birthTick := work.birthTick
  firstOutput := by rw [sameStrategy,sameTape]; exact work.firstOutput
  updates := work.updates.advance virtualTicks physicalTicks _ _ growth shrink callback
  elapsed := by simp [ChildDeletionCharge.advance,elapsed,work.elapsed,Nat.add_assoc]
  count := by simp [ChildDeletionCharge.advance,published,work.count]

end AdaptiveRefresh.Main.Reduction


