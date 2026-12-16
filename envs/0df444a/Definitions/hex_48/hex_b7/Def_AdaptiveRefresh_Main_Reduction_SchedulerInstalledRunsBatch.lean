-- Prove2me | Definitions.hex_48.hex_b7.Def_AdaptiveRefresh_Main_Reduction_SchedulerInstalledRunsBatch
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerInstalledRunsBatch
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T18:00:05.82768+00:00
-- url     : https://prove2.me/theorems/48b761bc-3230-5dec-9a64-0048dbd24369
-- title:
--   Installed scheduler register, activation, and initial decomposition state
-- statement:
--   Record the register cover, mounted child agreement, and the first routed decomposition checkpoint.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
import Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
import Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
import Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
import Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
import Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
import Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
import Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
import Definitions.hex_4b.hex_7f.Def_AdaptiveRefresh_Main_Reduction_SchedulerArena
import Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
import Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
import Definitions.hex_8a.hex_ff.Def_AdaptiveRefresh_Main_Reduction_SchedulerProbabilityBatch
import Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
import Definitions.hex_1e.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerBirthInput
import Definitions.hex_a0.hex_8f.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildInputs
import Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog
import Definitions.hex_ac.hex_1e.Def_AdaptiveRefresh_Main_Reduction_SchedulerYieldGuards
import Definitions.hex_af.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDrawLaw
import Definitions.hex_dd.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs
import Definitions.hex_15.hex_67.Def_AdaptiveRefresh_Main_Reduction_SchedulerSamplerConfiguration
import Definitions.hex_4d.hex_05.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedger
import Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def schedulerPhysicalRegisters (regs : List (Bool × ℕ)) : List (Bool × ℕ) :=
  (List.range 64).flatMap (fun j => [(false,j),(true,j)]) ++
    regs.map (fun r => (r.1,childReg r.2))

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def schedulerInstructionStores (op : OnlineInstruction) (s : ArithmeticState) : List (Bool × ℕ) :=
  match op with
  | .core ins => childStoreAt ins s
  | _ => []

structure ChildReady (entry : ℕ → ℕ) (n m : ℕ) (η : ℝ) (G : Graph)
    (ω childTape : ℕ → ℝ) (s ch : InteractionState) : Prop where
  pc : s.machine.pc = entry ch.machine.pc
  machine : ch.machine = activeChildState s.machine ch.machine.pc
  inputs : ChildInputArrays s.machine n m η G ch.message
  fits : s.machine.nr 1 < 2^s.machine.nr 2
  log : ChildLogConfigured s.machine
  running : s.done = false
  tape : ∀ i, ω (s.history.2.2.length+i) = childTape (ch.history.2.2.length+i)

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

noncomputable def SchedulerFirstDecomposition (C K samplingK d n m T slots : ℕ)
    (P decomposer : OnlineProgram) (ε : ℝ) (G : Graph) (S rootStrategy : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (rootSlot : 1 ≤ slots) : Prop :=
    let sampler := configurableAdditiveProgram 2000 2001
    let b := capacityBits m
    let bits := (d+1)*b
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let callback := entry+schedulerBodyLength decomposer+schedulerBodyLength sampler
    let bootTime := (5*b+28+(d+4+(4*bits+6)+8))+(64+8*bits+26*G.length)
    let start := (({G := G} : InteractionState),tapes)
    let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun s => popActivationTape (schedulerActiveSlot slots s))
    ∃ k ticks, ticks ≤ k*(4*bits+18)+2 ∧ ∃ (stores : List (Bool × ℕ)) (frame : Snapshot),
      let first := ((routed^[bootTime]) start).1
      let q := ((routed^[ticks+bootTime]) start).1
      let source := interaction decomposer n m 0 T (schedulerConductance K m) G false
        rootStrategy (tapes ⟨1,by omega⟩) k
      q.machine.pc = callback ∧ q.G = G ∧ q.outputs = [] ∧ q.work = bootTime+ticks ∧
        frame.H = readOutput (activeChildState q.machine source.machine.pc) ∧
        (pausedYield decomposer n m 0 T (schedulerConductance K m) G false (tapes ⟨1,by omega⟩) source).outputs =
          [frame] ∧ ChildRunFrame first.machine q.machine ∧
        ChildLogSegment first.machine q.machine stores ∧ stores.length ≤ k ∧
        q.done = false ∧ q.machine.halted = false ∧ q.machine.nr 1 = 1 ∧ q.machine.nr 2 = bits ∧
        q.machine.nr 56 = 32*2^bits ∧ q.machine.nr 57 = 8*2^bits ∧
        activeChildState q.machine (source.machine.pc+1) =
          (pausedYield decomposer n m 0 T (schedulerConductance K m) G false (tapes ⟨1,by omega⟩) source).machine ∧
        q.machine.nr 54 = schedulerChildEntry entry decomposer (source.machine.pc+1) ∧
        source.done = false ∧ source.machine.halted = false ∧ decomposer[source.machine.pc]? = some .yield ∧
        SchedulerEmptyLedger q.machine ∧
        ((routed^[ticks+bootTime]) start).2 =
          Function.update tapes (⟨1,by omega⟩ : Fin (slots+1)) (fun i => tapes ⟨1,by omega⟩ (source.history.2.2.length+i)) ∧
        ChildInputArrays q.machine n m (schedulerConductance K m) G ([],[]) ∧
        DecomposerInputLayout (18*2^bits) G.length q.machine ∧
        q.machine.nr 58 = 18*2^bits+childInputCells n G.length ∧ q.machine.nr 63 = 0 ∧
        (∀ i < ticks, let v := ((routed^[i+bootTime]) start).1
          entry ≤ v.machine.pc ∧ v.machine.pc < schedulerChildEntry entry decomposer decomposer.length) ∧
        q.machine.nr 41 = 8*2^bits ∧
        q.machine.rm (q.machine.nr 57) = schedulerAccuracy C (schedulerConductance K m) ε ∧
        (∀ pieceEntry, entry ≤ pieceEntry →
          schedulerChildEntry entry decomposer decomposer.length ≤ pieceEntry →
          ∀ i < ticks+bootTime, let v := ((routed^[i]) start).1
          v.machine.pc = pieceEntry ∨ v ∈ schedulerDrawStates P → v.machine.nr 1 ≤ 1) ∧
        (let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes;
          counter^[ticks+bootTime] (({G := G} : InteractionState),fun _ => 0) =
            (q,Function.update (fun _ => 0) (⟨1,by omega⟩ : Fin (slots+1)) source.history.2.2.length)) ∧
        (∀ i < ticks+bootTime,
          ((routed^[i]) start).1.machine.pc < schedulerChildEntry entry decomposer decomposer.length) ∧
        q.machine.nr 38 = ledgerLogAddress bits (32*2^bits) 0 ∧
        q.machine.rr 62 = (10000*(samplingK*b^2) : ℕ)

end AdaptiveRefresh.Main.Reduction
end


