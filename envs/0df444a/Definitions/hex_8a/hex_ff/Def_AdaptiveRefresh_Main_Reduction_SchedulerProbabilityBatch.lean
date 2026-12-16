-- Prove2me | Definitions.hex_8a.hex_ff.Def_AdaptiveRefresh_Main_Reduction_SchedulerProbabilityBatch
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerProbabilityBatch
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T16:07:19.003223+00:00
-- url     : https://prove2.me/theorems/8aff8604-8813-5e99-909e-c4e41d524554
-- title:
--   Scheduler tape views and activated sampler failure events
-- statement:
--   Define the quiet intervals, induced strategies, and tape events used to bound scheduler failures.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_af.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDrawLaw
import Definitions.hex_ac.hex_1e.Def_AdaptiveRefresh_Main_Reduction_SchedulerYieldGuards
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification
import Definitions.hex_8a.hex_03.Def_AdaptiveRefresh_Main_Reduction_TapeReplay
import Definitions.hex_11.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerStateObservation
import Definitions.hex_a0.hex_8f.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildInputs
import Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints
import Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
import Definitions.hex_6c.hex_02.Def_AdaptiveRefresh_Main_RAMExecutionBounds

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

abbrev BernsteinRoutedState (slots : ℕ) :=
  InteractionState × (Fin (slots+1) → BucketTape)

structure BernsteinQuiet
    (P : OnlineProgram) (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (start : BernsteinRoutedState slots) (ticks : ℕ) (forbidden : List ℕ) : Prop where
  noread : ∀ i ≤ ticks, let q := (bernsteinRoutedStep slots P n m T ε G S)^[i] start
    q.2 = start.2 ∧ q.1.history.2.2 = start.1.history.2.2
  avoid : ∀ i < ticks, let q := (bernsteinRoutedStep slots P n m T ε G S)^[i] start
    q.1.machine.pc ∉ forbidden

structure BernsteinCheckpointTime
    (P : OnlineProgram) (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (full : Fin (slots+1) → BucketTape)
    (atTime : ℕ) (s : BernsteinRoutedState slots) : Prop where
  reached : (bernsteinRoutedStep slots P n m T ε G S)^[atTime]
    (({G := G} : InteractionState),full) = s

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open MeasureTheory AdaptiveRefresh.Main
open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

noncomputable def BernsteinSamplerReference : Prop :=
  ∀ confidence : ℝ, 0 < confidence →
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n+m+2)^1 → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T η G S (fun live output =>
        opNorm (laplacian n output-laplacian n live) ≤ η*initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m confidence)

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open MeasureTheory Classical

namespace AdaptiveRefresh.Main.Reduction

def routedTapeStep {Slot State : Type*} [DecidableEq Slot] (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → ℕ → ℝ) (s : State × (Slot → ℕ)) : State × (Slot → ℕ) :=
  let j := select s.1
  (advance s.1 (tapes j (s.2 j)), Function.update s.2 j (s.2 j + 1))

noncomputable def routedReadStep {State Slot : Type*} [DecidableEq Slot]
    (draw : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → ℕ → ℝ) (s : State × (Slot → ℕ)) : State × (Slot → ℕ) := by
  classical
  exact if s.1 ∈ draw then routedTapeStep select advance tapes s else (advance s.1 0,s.2)

def unreadActivationTapes {k : ℕ} (tapes : Fin (k+1) → BucketTape) (seen : Fin (k+1) → ℕ) :
    Fin (k+1) → BucketTape := fun j i => tapes j (seen j+i)

abbrev SchedulerMonitor (slots : ℕ) := InteractionState × (Fin (slots+1) → ℕ)

def schedulerPauseEvent (decomposition piece : ℕ) : Set InteractionState :=
  {s | s.machine.pc = decomposition ∨ s.machine.pc = piece}

def schedulerLiveEntry (slots entry : ℕ) (slot : Fin (slots+1)) : Set InteractionState :=
  {s | s.done = false ∧ s.machine.halted = false ∧ s.machine.pc = entry ∧ schedulerActiveSlot slots s = slot}

noncomputable def monitorScheduler (slots decomposition piece : ℕ) (advance : InteractionState → ℝ → InteractionState)
    (p : SchedulerMonitor slots) (draw : ℝ) : SchedulerMonitor slots := by
  classical
  let slot := schedulerActiveSlot slots p.1
  let next := if p.1 ∈ schedulerPauseEvent decomposition piece then
    Function.update p.2 slot (p.2 slot+1) else p.2
  exact (advance p.1 draw,next)

noncomputable def bernsteinMonitorAt
    (P : OnlineProgram) (slots decomposition piece n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape) (time : ℕ) :
    (InteractionState × (Fin (slots+1) → ℕ)) × (Fin (slots+1) → ℕ) :=
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P)
    (fun q => schedulerActiveSlot slots q.1) (monitorScheduler slots decomposition piece advance) full
  monitor^[time] ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)

structure BernsteinSlotObservation (P : OnlineProgram) (slots decomposition piece resume n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (slot : Fin (slots+1)) (history : History) (time : ℕ) : Prop where
  ordinal : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2 slot =
    childYieldCount history
  draws : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2 slot =
    history.2.2.length
  transcript : ∀ i < history.2.2.length, full slot i = replayTape history i
  available : ∀ i < time,
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full i).1.1 ∈ schedulerLiveEntry slots resume slot →
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full i).1.2 slot ≠ childYieldCount history

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

open MeasureTheory Filter Classical
open scoped Topology

namespace AdaptiveRefresh.Main.Reduction

variable {Slot State : Type*} [DecidableEq Slot]

noncomputable def routedChildStrategy (isMatch : History → ℕ → Prop)
    (reply : ℕ → History → EncodedUpdate) : Strategy :=
  fun h => reply (replayIndex isMatch h) h

noncomputable def replayedChildState (draw : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (slot : Slot) (h : History) (i : ℕ) : State × (Slot → ℕ) :=
  (routedReadStep draw select advance (Function.update tapes slot (replayTape h)))^[i] start

noncomputable def replayedChildResponse (draw arrivals : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (slot : Slot) (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate) : Strategy := by
  classical
  let replay := replayedChildState draw select advance tapes start slot
  let matchDelivery := fun h i =>
    let seen := replay h i
    seen.1 ∈ arrivals ∧ ordinal seen.1 = childYieldCount h ∧ seen.2 slot ≤ available h
  exact routedChildStrategy matchDelivery
    (fun i h => if matchDelivery h i then payload (replay h i).1 else ([],[]))

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

open MeasureTheory Classical
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def schedulerEncodedMessage (s : InteractionState) : EncodedUpdate :=
  let m := s.machine
  if m.nr 23 = 2 then
    (List.ofFn (fun i : Fin 2 => m.nm (m.nr 19+i.val)),[])
  else if m.nr 23 = 4 then
    (List.ofFn (fun i : Fin 4 => m.nm (m.nr 19+i.val)),[m.rm (m.nr 20)])
  else ([],[])

def schedulerDeliveryEvents (slots resume : ℕ) (slot : Fin (slots+1)) : Set (SchedulerMonitor slots) :=
  Prod.fst ⁻¹' schedulerLiveEntry slots resume slot

noncomputable def schedulerInducedStrategy (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) : Strategy :=
  let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
  replayedChildResponse (Prod.fst ⁻¹' schedulerDrawStates P) (schedulerDeliveryEvents slots resume slot)
    (fun p => schedulerActiveSlot slots p.1) (monitorScheduler slots decomposition piece advance)
    tapes ((({G := G} : InteractionState),fun _ => 0),fun _ => 0) slot (fun h => h.2.2.length)
    (fun p => p.2 slot) (fun p => schedulerEncodedMessage p.1)

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open MeasureTheory Classical

namespace AdaptiveRefresh.Main.Reduction

variable {Slot State : Type*} [DecidableEq Slot]

private noncomputable def firstBirthState (birth : Set State) (run : ℕ → State) : Bool × State := by
  classical
  let hit (_ : History) i := run i ∈ birth
  let first := replayIndex hit ([],[],[])
  exact (decide (hit ([],[],[]) first),run first)

noncomputable def routedBirthState (draw birth : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (start : State × (Slot → ℕ))
    (tapes : Slot → ℕ → ℝ) (slot : Slot) : Bool × State :=
  firstBirthState birth fun i => ((routedReadStep draw select advance
    (Function.update tapes slot (fun _ => 0)))^[i] start).1

noncomputable def schedulerFirstBirth (slots entry : ℕ) (P : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) :
    Bool × InteractionState :=
  let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
  routedBirthState (schedulerDrawStates P) (schedulerLiveEntry slots entry slot)
    (schedulerActiveSlot slots) advance (({G := G} : InteractionState),fun _ => 0) tapes slot

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

open MeasureTheory VehicleRoutingSurvey.Routing Classical AdaptiveRefresh.Main.RAMImplementation
open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

def schedulerBirthWords (s : InteractionState) : List ℕ :=
  List.ofFn (fun i : Fin (s.machine.nr 21) => s.machine.nm (s.machine.nr 17+i.val))

private def unitEdgeWords : List ℕ → Graph
  | id::u::v::more => ⟨id,u,v,1⟩ :: unitEdgeWords more
  | _ => []

def schedulerBirthGraph (words : List ℕ) : Graph := unitEdgeWords (words.drop 3)

private noncomputable def sampledBirthSuccess (K globalM : ℕ) (confidence η : ℝ)
    (words : List ℕ) (S : Strategy) (ω : BucketTape) : Prop :=
  let G := schedulerBirthGraph words
  let n := words.headD 0
  let bits := capacityBits (max 2 globalM)
  let strength := K*bits^2
  let B := sampledTransferBounds strength ((bits : ℝ)*confidence)
  Successful (sampledRefreshProgram strength) B n G.length 0 G.length η G true S
    (fun live output => opNorm (laplacian n output - laplacian n live) ≤ η * initialMaxDegree n G) ω

def schedulerBirthFailure {slots : ℕ} (slot : Fin (slots+1)) (K globalM : ℕ) (confidence η : ℝ)
    (birth : (Fin (slots+1) → BucketTape) → Bool × List ℕ)
    (response : (Fin (slots+1) → BucketTape) → Strategy) : Set (Fin (slots+1) → BucketTape) :=
  {tapes | let data := birth tapes
    data.1 = true ∧ ValidGraph (data.2.headD 0) (schedulerBirthGraph data.2) ∧
      ¬ sampledBirthSuccess K globalM confidence η data.2 (response tapes) (tapes slot)}

noncomputable def bernsteinChildBad (slots entry decompCallback pieceCallback resume K n m T : ℕ)
    (P : OnlineProgram) (ε confidence η : ℝ) (G : Graph) (S : Strategy) (slot : Fin (slots+1)) :
    Set (Fin (slots+1) → BucketTape) :=
  schedulerBirthFailure slot K m confidence η
    (fun tapes => let start := schedulerFirstBirth slots entry P n m T ε G S tapes slot
      (start.1,schedulerBirthWords start.2))
    (fun tapes => schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes slot)

end AdaptiveRefresh.Main.Reduction
end


