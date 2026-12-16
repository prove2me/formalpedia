-- Prove2me | Definitions.hex_15.hex_67.Def_AdaptiveRefresh_Main_Reduction_SchedulerSamplerConfiguration
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerSamplerConfiguration
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T23:03:23.165511+00:00
-- url     : https://prove2.me/theorems/1567939c-e6d4-5f9a-8a24-dd75471bf657
-- title:
--   Register-configured version of the published additive sampler
-- statement:
--   The scheduler supplies a sampling coefficient in two reserved real registers and uses the published additive RAM code for the rest of the child program.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_f7.hex_e7.Def_AdaptiveRefresh_Main_RAMProgram

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

/-- Replace only the two literal copies of the sampling coefficient.
The dedicated real register contains the coefficient before the child runs. -/
def configurableAdditiveProgram (coefficient zero : ℕ) : OnlineProgram :=
  ((sampledRefreshProgram 0).set 126 (.core (.realAdd 61 coefficient zero))).set 316
    (.core (.realAdd 144 coefficient zero))

/-- The outer capacity's bit length is already in real register 2.
The arithmetic RAM computes the sampling coefficient without rounding. -/
def samplingStrengthCode (K : ℕ) : List ArithmeticInstruction :=
  [.realConst 60 ((10000*K : ℕ) : ℚ),.realMul 61 2 2,.realMul 62 60 61,.realConst 63 0]

/-- Only real register operands interfere with the injected coefficient. -/
def realOperands : OnlineInstruction → List ℕ
  | .core (.realConst d _) | .core (.realLoad d _) | .core (.realStore _ d) => [d]
  | .core (.realAdd d x y) | .core (.realSub d x y) | .core (.realMul d x y) |
    .core (.realDiv d x y) => [d,x,y]
  | .core (.realBranch x y _ _) => [x,y]
  | .inputReal d _ | .updateReal d _ | .uniform d => [d]
  | _ => []

def supplyRealParameter (r : ℕ) (x : ℝ) (s : InteractionState) : InteractionState :=
  {s with machine := {s.machine with rr := Function.update s.machine.rr r x}}

end AdaptiveRefresh.Main.Reduction


