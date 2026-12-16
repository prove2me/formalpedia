-- Prove2me | Definitions.hex_19.hex_31.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseStart
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerDenseStart
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T00:27:35.137221+00:00
-- url     : https://prove2.me/theorems/1931b45c-31bc-59d1-bc82-85c8cd591c27
-- title:
--   Initial dispatch and parameter setup for the dense scheduler
-- statement:
--   Reuse the packed RAM branch in the initial dispatcher and specify the dense entry code that sets capacity, conductance and child accuracy.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
import Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
import Definitions.hex_1a.hex_23.Def_AdaptiveRefresh_Main_Reduction_PackedWeightedGraph

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private def schedulerExactProgram : OnlineProgram :=
  let setup : OnlineProgram :=
    [.core (.natConst 0 0), .core (.natConst 1 1), .inputNat 25 1, .core (.natConst 7 2),
     .inputNat 41 7, .core (.natAdd 2 25 25), .core (.natAdd 2 2 25), .core (.natAdd 2 2 1),
     .core (.natConst 48 3), .core (.natConst 49 1), .core (.natConst 50 0)]
  let copyEdge : OnlineProgram :=
    [.inputNat 3 48, .core (.natAdd 48 48 1), .inputNat 8 48, .core (.natAdd 48 48 1),
     .inputNat 9 48, .core (.natAdd 48 48 1), .inputReal 0 49, .core (.natAdd 49 49 1)] ++
    packedWeightedInsert.map .core ++ [.core (.natAdd 50 50 1), .core (.jump setup.length)]
  let yieldPC := setup.length+1+copyEdge.length
  let insertPC := yieldPC+4
  let insertFields : OnlineProgram :=
    [.core (.natConst 7 2), .updateNat 8 7, .core (.natConst 7 3), .updateNat 9 7, .updateReal 0 0]
  let insert := insertFields ++ packedWeightedInsert.map .core ++ [.core (.jump yieldPC)]
  setup ++ [.core (.natBranch 41 50 yieldPC (setup.length+1))] ++ copyEdge ++
    [.yield, .updateNat 10 0, .updateNat 3 1, .core (.natBranch 10 0 insertPC (insertPC+insert.length))] ++
    insert ++ packedWeightedDelete.map .core ++ [.core (.jump yieldPC)]

private def moveOnlineProgram (base : ℕ) (p : OnlineProgram) : OnlineProgram :=
  p.map fun op => match op with
    | .core (.natBranch x y a b) => .core (.natBranch x y (base+a) (base+b))
    | .core (.realBranch x y a b) => .core (.realBranch x y (base+a) (base+b))
    | .core (.jump t) => .core (.jump (base+t))
    | other => other

private def chooseWeightBranch : OnlineProgram :=
    [.core (.natConst 0 0), .inputNat 32 0, .core (.natConst 1 1), .inputNat 25 1,
     .core (.natBranch 32 0 6 5), .core (.natBranch 25 32 6 (6+schedulerExactProgram.length))]

private def exactDispatchPrefix : OnlineProgram :=
  chooseWeightBranch ++ moveOnlineProgram 6 schedulerExactProgram

/-- Keep the verified exact branch and plug in a new dense branch at its
existing entry point. Branch targets in the new code are relocated. -/
def unweightedSchedulerProgram (dense : OnlineProgram) : OnlineProgram :=
  exactDispatchPrefix ++ moveOnlineProgram 95 dense

private def schedulerParameterPrelude : OnlineProgram :=
  [.core (.natConst 0 0), .inputReal 0 0, .core (.natAdd 0 25 0)]

private def schedulerCapacityPrefix : OnlineProgram :=
  embedCoreBlock schedulerParameterPrelude capacityBitsCode []

/-- The dense driver starts at the continuation after reading epsilon and
computing the conductance, additive tolerance and context stride exponent. -/
def schedulerParameterProgram (C K : ℕ) (continuation : OnlineProgram) : OnlineProgram :=
  embedCoreBlock schedulerCapacityPrefix (schedulerParametersCode C K)
    (continuation.map (relocateOnline 26))

end AdaptiveRefresh.Main.Reduction


