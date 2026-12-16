-- Prove2me | Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T12:10:04.625864+00:00
-- url     : https://prove2.me/theorems/1529db02-38ee-5b49-8bbf-738e43751db5
-- title:
--   The packed initial sampler birth packet
-- statement:
--   Describe the birth headers, parent labels and surviving edges emitted for a new sampler.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private def initialBirthPacket (key : ℕ) (labels edges : Graph) : Graph :=
  ⟨2,key,0,1⟩ :: ⟨labels.length,edges.length,0,1⟩ :: (labels++edges)

end AdaptiveRefresh.Main.Reduction


