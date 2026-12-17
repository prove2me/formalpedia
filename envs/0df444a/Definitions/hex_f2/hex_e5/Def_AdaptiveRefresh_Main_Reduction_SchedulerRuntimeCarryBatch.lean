-- Prove2me | Definitions.hex_f2.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerRuntimeCarryBatch
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerRuntimeCarryBatch
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T23:59:36.573118+00:00
-- url     : https://prove2.me/theorems/f2e57c01-2618-5b4c-bf54-7003407fad9f
-- title:
--   Saved root and replay account through the first installed pass
-- statement:
--   Relate the parked root buffer and the replay work account to the installed machine.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
import Definitions.hex_7c.hex_d3.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch
import Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
import Definitions.hex_b6.hex_af.Def_AdaptiveRefresh_Main_Reduction_SchedulerCalibration
import Definitions.hex_ac.hex_1e.Def_AdaptiveRefresh_Main_Reduction_SchedulerYieldGuards
import Definitions.hex_48.hex_b7.Def_AdaptiveRefresh_Main_Reduction_SchedulerInstalledRunsBatch
import Definitions.hex_8a.hex_ff.Def_AdaptiveRefresh_Main_Reduction_SchedulerProbabilityBatch
import Definitions.hex_29.hex_28.Def_AdaptiveRefresh_Main_Reduction_SchedulerCosts
import Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints
import Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
import Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def installedRootBuffer
    {decomposer : OnlineProgram} {entry other n m : ℕ} {regs : List (Bool × ℕ)}
    {φ : ℝ} {G : Graph} {s root : ArithmeticState}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G s root) (same : entry = other) :
    BernsteinRootBuffers decomposer other regs n m φ G s root :=
  same ▸ saved

structure SchedulerParkedBirthInput (child : OnlineProgram) (entry base endAt : ℕ)
    (η : ℝ) (parents : List ℕ) (edges : Graph) (parked : InteractionState) (buffer : ArithmeticState) : Prop where
  input : ChildInputArrays buffer parents.length edges.length η edges ([],[])
  labels : ChildArray buffer.nm (buffer.nr 19+4) parents.length parents
  resumePC : buffer.nr 54 = schedulerChildEntry entry child parked.machine.pc
  nativeFits : parked.machine.pc ≤ child.length
  block : SchedulerBirthInputBlock base endAt parents.length buffer

structure SchedulerParkedEraseInput (child : OnlineProgram) (entry : ℕ) (η : ℝ)
    (batch : PieceBatch) (id : ℕ) (old new : InteractionState) (before after : ArithmeticState) : Prop where
  input : ChildInputArrays after batch.start.parent.length batch.start.live.length η batch.start.live ([1,id],[])
  bases : ∀ j, 17 ≤ j → j ≤ 22 → after.nr j = before.nr j
  natLength : after.nr 23 = 2
  realLength : after.nr 24 = 0
  labels : ChildArray after.nm (after.nr 19+4) batch.start.parent.length batch.start.parent
  resumePC : after.nr 54 = schedulerChildEntry entry child new.machine.pc
  nativeFits : new.machine.pc ≤ child.length
  drawPrefix : old.history.2.2.IsPrefix new.history.2.2

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure BernsteinReplayAccount (birthRate eraseRate baseRecords baseWork inputBase records work : ℕ)
    (s : ArithmeticState) where
  charge : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork records work (s.nr 59)
  inputCursor : s.nr 58 ≤ inputBase+4*(baseRecords+records)

end AdaptiveRefresh.Main.Reduction
end


