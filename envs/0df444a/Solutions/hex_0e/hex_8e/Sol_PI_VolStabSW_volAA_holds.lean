-- Prove2me | solution 1 for PI.VolStabSW.volAA_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T13:35:41.552957+00:00
-- url     : https://prove2.me/submissions/c9b17307-2e51-46a3-b98d-0aa87921862c

import Mathlib
import Definitions.hex_54.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensVolTop
import Definitions.hex_cf.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensChLift
import Definitions.hex_48.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensVolDone
import Theorems.hex_8c.hex_f3.Thm_PI_VolStabSW_volAA_of_lift
import Theorems.hex_ab.hex_ec.Thm_PI_VolStabSW_chLift_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabSW
theorem solution : VolAA := by
  first
  | exact (PI.VolStabSW.volAA_of_lift PI.VolStabSW.chLift_holds)
  | (intros; exact (PI.VolStabSW.volAA_of_lift PI.VolStabSW.chLift_holds))
  | (apply PI.VolStabSW.chLift_holds <;> first | assumption | infer_instance)
