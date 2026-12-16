-- Prove2me | Definitions.hex_52.hex_58.Def_AdaptiveRefresh_Main_Reduction_SchedulerSparseSteps
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerSparseSteps
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T00:44:28.513176+00:00
-- url     : https://prove2.me/theorems/5258698d-7b0f-5ed3-aae5-177062178b36
-- title:
--   Packed index invariant for the scheduler's exact branch
-- statement:
--   Relate each edge ID in the exact branch's output array to the position stored in the scheduler's index table.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_19.hex_31.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseStart

set_option autoImplicit false
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

def WeightedPackedIndex (base : ℕ) (s : ArithmeticState) : Prop :=
  ∀ i < s.nm 0, s.nm (base+s.nm (3*i+1)) = i+1

end AdaptiveRefresh.Main.Reduction


