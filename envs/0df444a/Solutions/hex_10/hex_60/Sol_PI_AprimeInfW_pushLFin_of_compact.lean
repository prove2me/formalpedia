-- Prove2me | solution 1 for PI.AprimeInfW.pushLFin_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:38:05.114844+00:00
-- url     : https://prove2.me/submissions/c9a37583-0790-4128-acd7-59b0ac6c6ba5

import Mathlib
import Definitions.hex_cb.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstTestOfPolarWh
import Definitions.hex_0e.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WittInfHolds
import Definitions.hex_e1.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstFin
import Theorems.hex_d2.hex_78.Thm_PI_AprimeInfW_properOrb_of_compact
import Theorems.hex_7e.hex_98.Thm_PI_AprimeInfW_pushLFin_of_proper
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
theorem solution (hH : MassDataMassesW.HinfCompact) : PushLFin := by
  exact pushLFin_of_proper (properOrb_of_compact hH)
