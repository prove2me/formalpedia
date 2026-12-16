-- Prove2me | Definitions.hex_3f.hex_2c.Def_AdaptiveRefresh_Main_Reduction_SchedulerLinkedProgram
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerLinkedProgram
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T08:56:56.836901+00:00
-- url     : https://prove2.me/theorems/3f2c7d26-bed0-5752-b428-3271d3045153
-- title:
--   The concrete unweighted Bernstein scheduler program
-- statement:
--   Link the initialized arena, decomposer, additive sampler, and frame coordinator into one RAM program.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
import Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
import Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def scheduledUnweightedProgram (C K samplingK d : ℕ) (decomposer additive : OnlineProgram)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler) (normalize : Bool := false) : OnlineProgram :=
  let start := schedulerInitializedPrefix C K d
  let entry := start.length+(schedulerBootCode 0 samplingK 0).length
  let boot := schedulerBootCode start.length samplingK entry
  let addEntry := entry+schedulerBodyLength decomposer
  let coordinator := schedulerCoordinatorProgram (addEntry+schedulerBodyLength additive) addEntry
    (schedulerReturnTargets entry decomposer additive) regs retire reconcile normalize
  let callbacks := schedulerCallbacks regs retire
  schedulerProgram (start ++ boot) decomposer additive coordinator callbacks.1 callbacks.2

def schedulerRegisters (decomposer additive : OnlineProgram) : List (Bool × ℕ) :=
  (((List.range 33).map (false,·)) ++ [(true,0),(true,1)] ++
    switchRegistersWithStrength decomposer additive).eraseDups

def bernsteinSchedulerProgram (C K samplingK d : ℕ) (decomposer : OnlineProgram)
    (normalize : Bool := false) : OnlineProgram :=
  let additive := configurableAdditiveProgram 2000 2001
  scheduledUnweightedProgram C K samplingK d decomposer additive (schedulerRegisters decomposer additive)
    schedulerRetireHandler schedulerReconcileHandler normalize

end AdaptiveRefresh.Main.Reduction


