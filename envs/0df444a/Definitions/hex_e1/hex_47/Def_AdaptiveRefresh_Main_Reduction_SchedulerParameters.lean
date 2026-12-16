-- Prove2me | Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerParameters
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T23:08:21.588069+00:00
-- url     : https://prove2.me/theorems/e147138c-9d5d-5016-9007-c3f241d52122
-- title:
--   Conductance, accuracy and capacity parameters for the scheduler
-- statement:
--   Define the scheduler's conductance and child accuracy, and the RAM block that computes them from the capacity bit length.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

noncomputable def schedulerConductance (K : ℝ) (m : ℕ) : ℝ :=
  (K * (2 * (capacityBits (max 2 m) : ℝ)) ^ 4)⁻¹

noncomputable def schedulerAccuracy (C φ ε : ℝ) : ℝ :=
  ε * φ ^ 5 / (2 * C ^ 2)

/-- Input: accuracy in real register 0 and capacity bits in real register 2.
Output: conductance in register 6 and the child's additive tolerance in 7. -/
def schedulerParametersCode (C K : ℕ) : List ArithmeticInstruction :=
  [.realAdd 3 2 2, .realMul 3 3 3, .realMul 3 3 3, .realConst 4 K, .realMul 3 3 4,
   .realConst 5 1, .realDiv 6 5 3, .realMul 7 6 6, .realMul 7 7 7, .realMul 7 7 6,
   .realMul 7 0 7, .realConst 8 (2 * C ^ 2 : ℕ), .realDiv 7 7 8]

private noncomputable def capacityLogFactor : ℝ := 2 + 2 / Real.log 2

private noncomputable def additiveScaleConstant (C K : ℝ) : ℝ :=
  2 * C ^ 2 * (K * capacityLogFactor ^ 4) ^ 5

end AdaptiveRefresh.Main.Reduction


