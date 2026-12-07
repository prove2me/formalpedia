-- Prove2me | solution 3 for PI.BesselDerivW.liftA_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:20.468492+00:00
-- url     : https://prove2.me/submissions/df0125a5-32e5-4bd2-8bb4-c70231a03273

import Mathlib
import Definitions.hex_dd.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BesselDerivatives_LiftAOneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
noncomputable section
open PI PI.BesselDerivW
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem solution (a : E →L[ℝ] E) (p : ℝ × E) : liftA a p = (0, a p.2) := by 
  rfl
