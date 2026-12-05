-- Prove2me | solution 1 for PI.AprimeInfW.pushCont_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:54:20.031408+00:00
-- url     : https://prove2.me/submissions/6b882a26-654b-4ac8-bbcb-d45f1bdcd531

import Mathlib
import Definitions.hex_cb.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstTestOfPolarWh
import Definitions.hex_0e.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WittInfHolds
import Definitions.hex_e1.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstFin
import Theorems.hex_16.hex_66.Thm_PI_AprimeInfW_frame_independent_at_infinity
import Theorems.hex_d2.hex_78.Thm_PI_AprimeInfW_properOrb_of_compact
import Theorems.hex_01.hex_61.Thm_PI_AprimeInfW_pushCont_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
theorem solution (hH : MassDataMassesW.HinfCompact) : PushCont := by
  exact pushCont_of frame_independent_at_infinity (properOrb_of_compact hH)
