-- Prove2me | Definitions.hex_b6.hex_af.Def_AdaptiveRefresh_Main_Reduction_SchedulerCalibration
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerCalibration
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T13:52:00.538799+00:00
-- url     : https://prove2.me/theorems/b6af595b-5d51-52c3-a63d-eee56b3794aa
-- title:
--   Registers reserved for scheduler replay calibration
-- statement:
--   Record the preserved log origin, root stride, and sampler strength, together with the instruction predicate that protects them.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
import Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
import Definitions.hex_ac.hex_1e.Def_AdaptiveRefresh_Main_Reduction_SchedulerYieldGuards

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1350000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts

structure SchedulerCalibrationFrame (source target : ArithmeticState) : Prop where
  logBase : target.nr 38 = source.nr 38
  rootStride : target.nr 61 = source.nr 61
  samplerStrength : target.rr 62 = source.rr 62

def BernsteinReplayCalibrated (bits floor strength : ℕ) (s : ArithmeticState) : Prop :=
  s.nr 38 = ledgerLogAddress bits floor 0 ∧
  s.nr 61 = 2*2^bits ∧ s.rr 62 = (10000*strength : ℕ)

def SchedulerCalibrationInstruction (op : ArithmeticInstruction) : Prop :=
  destination (.core op) ≠ some (false,38) ∧
  destination (.core op) ≠ some (false,61) ∧ destination (.core op) ≠ some (true,62)

end AdaptiveRefresh.Main.Reduction


