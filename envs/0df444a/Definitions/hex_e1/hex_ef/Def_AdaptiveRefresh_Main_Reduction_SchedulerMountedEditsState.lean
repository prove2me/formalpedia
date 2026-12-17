-- Prove2me | Definitions.hex_e1.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsState
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsState
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-17T00:54:52.179741+00:00
-- url     : https://prove2.me/theorems/e1ef8bdc-0bd1-546e-817b-ad22d218ab4b
-- title:
--   Mounted child state
-- statement:
--   Record the state and checked propositions used in the mounted edit replay.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_7c.hex_d3.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch
import Definitions.hex_48.hex_b7.Def_AdaptiveRefresh_Main_Reduction_SchedulerInstalledRunsBatch
import Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
import Definitions.hex_8a.hex_ff.Def_AdaptiveRefresh_Main_Reduction_SchedulerProbabilityBatch
import Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
import Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
import Definitions.hex_43.hex_6b.Def_AdaptiveRefresh_Main_Reduction_SchedulerReconciliationScan
import Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
import Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
import Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
import Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog
import Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
import Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
import Definitions.hex_f2.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerRuntimeCarryBatch
import Definitions.hex_1e.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerBirthInput
import Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
import Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization
import Definitions.hex_ac.hex_1e.Def_AdaptiveRefresh_Main_Reduction_SchedulerYieldGuards
import Definitions.hex_d5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerControl
import Definitions.hex_cc.hex_ea.Def_AdaptiveRefresh_Main_Reduction_SchedulerDirectory
import Definitions.hex_db.hex_0a.Def_AdaptiveRefresh_Main_Reduction_SchedulerSamplerLifetime

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure ReconcilePieceState (s t : ArithmeticState) (childPC slots rowCap : ℕ)
    (baseRows : ℕ → ℕ → Option Edge) (rows : ℕ → Option Edge) (parents : List ℕ) : Prop where
  registers : ∀ j, j ∈ ([1,2,19,27,28,36,37,38,40,41,45,56,57,58,59,60,61] : List ℕ) → t.nr j = s.nr j
  bound : ∀ i, (rows i).isSome = true → i < rowCap
  storage : ∃ nodes, SchedulerLedgerContents t (Function.update baseRows (s.nr 1) rows) nodes
  banks : PackedLedgerFrame s t (slots*rowCap+1)
  source : readOutput (activeChildState t childPC) = readOutput (activeChildState s childPC)
  labels : ChildArray t.nm (t.nr 19+4) parents.length parents

structure SchedulerPrivateCommitFrame (slots rowCap : ℕ) (s t : ArithmeticState) : Prop where
  others : ∀ ctx < 2^s.nr 2, 0 < ctx → ctx ≠ s.nr 1 → ∀ i,
    contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
    contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i
  coordinator : ∀ i, (∀ k, i ≠ 8*k+1 ∧ i ≠ 8*k+3 ∧ i ≠ 8*k+5) →
    contextBankView t.nm (s.nr 56) (s.nr 2) 0 i = contextBankView s.nm (s.nr 56) (s.nr 2) 0 i
  arrays : ∀ i, 3*(slots*rowCap+1) < i → i < s.nr 56 →
    i < metadataHead s ∨ metadataHead s+9 ≤ i → t.nm i = s.nm i ∧ t.rm i = s.rm i
  control : ∀ j, j ∈ ([2,19,28,38,41,56,57,58,59,60,61,63] : List ℕ) → t.nr j = s.nr j
  samplerStrength : t.rr 62 = s.rr 62

def schedulerCallbackEnd (base dispatch : ℕ) (regs : List (Bool × ℕ)) : ℕ :=
  base+(schedulerParkCode base regs).length+
    (schedulerReconcileCode (base+14*regs.length+24) dispatch).length

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure SchedulerMountedEdit (bits floor : ℕ) (rows : Graph) (rest : List PieceEdit)
    (s mounted : InteractionState) (ticks : ℕ) : Prop where
  status : mounted = {s with machine := mounted.machine,work := s.work+ticks}
  active : 2 ≤ mounted.machine.nr 1
  width : mounted.machine.nr 2 = bits
  floorAt : mounted.machine.nr 56 = floor
  stride : mounted.machine.nr 61 = 2*2^bits
  rootNat : contextBankView mounted.machine.nm floor bits 1 = contextBankView s.machine.nm floor bits 1
  rootReal : contextBankView mounted.machine.rm floor bits 1 = contextBankView s.machine.rm floor bits 1
  marks : ∀ k, mounted.machine.nm (frameRemovalAddress bits floor k) = s.machine.nm (frameRemovalAddress bits floor k)
  remaining : mounted.machine.nr 60 = frameRecordCount rest
  cursor : mounted.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1)

/-- A callback changes the selected bank and the packed ledger. The
same proof reconnects births and deletions to the root cursor. -/

abbrev schedulerEraseHandlerTicks (bits savedRegs : ℕ) : ℕ :=
  (4*bits+13)+(6+((24+savedRegs*(4*bits+11))+(4*bits+13)))

abbrev schedulerEraseDeliveryTicks (bits savedRegs : ℕ) : ℕ :=
  schedulerEraseHandlerTicks bits savedRegs+(4*bits+38)

structure SchedulerEraseMountTrace
    (P : OnlineProgram) (bits savedRegs eraseStart eraseEnd resumeStart n m T mount selected : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) : Prop where
  delivery_le : schedulerEraseDeliveryTicks bits savedRegs ≤ mount
  unchanged : ((onlineStep P n m 0 T ε G false S ω)^[mount] s).history.2.2 = s.history.2.2
  handler : ∀ i, 4*bits+38 ≤ i → i < schedulerEraseDeliveryTicks bits savedRegs →
    let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc
    eraseStart ≤ pc ∧ pc < eraseEnd
  dispatch : ∀ i, schedulerEraseDeliveryTicks bits savedRegs ≤ i → i < mount →
    let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
    resumeStart ≤ q.machine.pc ∧ q.machine.nr 1 = selected

abbrev schedulerLiveBirthMountTicks (bits savedRegs labels edges : ℕ) : ℕ :=
  4*bits+48+(((savedRegs+1)*(4*bits+11)+4)+((12*bits+45)+(7*labels+26*edges+43)))

abbrev schedulerLiveBirthTickLimit (bits savedRegs labels edges virtualTicks : ℕ) : ℕ :=
  schedulerLiveBirthMountTicks bits savedRegs labels edges+768*(savedRegs+1)*(bits+1)^2*(virtualTicks+edges+1)

abbrev schedulerLiveEraseTickLimit (bits beforeLength savedRegs virtualTicks gap : ℕ) : ℕ :=
  4*bits+38+((2*beforeLength+3)+((4*bits+13)+(6+((24+savedRegs*(4*bits+11))+(4*bits+13)))))+
    768*(savedRegs+1)*(bits+1)^2*(virtualTicks+gap+1)

end AdaptiveRefresh.Main.Reduction
end


