-- Prove2me | Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T11:44:01.087604+00:00
-- url     : https://prove2.me/theorems/92a1bbf2-3d37-53d0-a22b-c201bf517b32
-- title:
--   Read and write the packed edge fields in the first report
-- statement:
--   Describe the natural-memory representation of an edge emitted into the initial sampler report.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_65.hex_c3.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialFilter

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private def initialReadEdge (bank : ℕ → ℕ) (address stride : ℕ) : Edge :=
  ⟨bank address,bank (address+stride),bank (address+2*stride),1⟩

private def initialWriteEdge (bank : ℕ → ℕ) (address stride : ℕ) (e : Edge) : ℕ → ℕ :=
  Function.update (Function.update (Function.update bank address e.id) (address+stride) e.u)
    (address+2*stride) e.v

end AdaptiveRefresh.Main.Reduction


