-- Prove2me | solution 2 for PI.continuous_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:48:01.299575+00:00
-- url     : https://prove2.me/submissions/23e1a204-c39d-4244-862e-18315f09eec4

import Definitions.hex_27.hex_53.Def_Formalism_PeriodIntegrals_HaarDefs
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_dd.hex_22.Def_Formalism_PeriodIntegrals_ContinuousExpLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open PI
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
theorem solution : Continuous (fun x : Mt k r => (Matrix.of x : Mx k r)) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
