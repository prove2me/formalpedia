-- Prove2me | solution 2 for PI.AprimeInfW.pushCont_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:21:23.551894+00:00
-- url     : https://prove2.me/submissions/9bc19f70-c5b8-4e68-bf70-a25a8c3d91d5

import Mathlib
import Definitions.hex_cb.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstTestOfPolarWh
import Definitions.hex_0e.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WittInfHolds
import Definitions.hex_e1.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstFin
import Theorems.hex_d2.hex_78.Thm_PI_AprimeInfW_properOrb_of_compact
import Theorems.hex_16.hex_66.Thm_PI_AprimeInfW_frame_independent_at_infinity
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
namespace PI.AprimeInfW
theorem _root_.solution (hH : MassDataMassesW.HinfCompact) : PushCont :=
  pushCont_of frame_independent_at_infinity (properOrb_of_compact hH)
end PI.AprimeInfW
