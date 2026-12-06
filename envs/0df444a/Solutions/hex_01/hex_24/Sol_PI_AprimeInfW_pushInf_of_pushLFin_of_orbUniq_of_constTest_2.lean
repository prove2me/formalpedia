-- Prove2me | solution 2 for PI.AprimeInfW.pushInf_of_pushLFin_of_orbUniq_of_constTest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:55:16.063963+00:00
-- url     : https://prove2.me/submissions/2cd6ff10-98cf-4ade-a0d5-928f15d731cb

import Mathlib
import Definitions.hex_5f.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DetNZHolds
import Definitions.hex_e7.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SdTestC
import Definitions.hex_cf.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_AprimeInfOfLeaves
import Definitions.hex_30.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushTop
import Theorems.hex_d3.hex_46.Thm_PI_AprimeInfW_detNZ_holds
import Theorems.hex_1d.hex_5b.Thm_PI_AprimeInfW_invFib_holds
import Theorems.hex_9c.hex_4a.Thm_PI_AprimeInfW_invPush_holds
import Theorems.hex_04.hex_50.Thm_PI_AprimeInfW_lfFib_holds
import Theorems.hex_91.hex_96.Thm_PI_AprimeInfW_lfPush_of
import Theorems.hex_01.hex_17.Thm_PI_AprimeInfW_pushInf_of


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
theorem _root_.solution (hL : PushLFin) (hU : OrbUniq) (hC : ConstTest) : PushInf :=
  pushInf_of invPush_holds invFib_holds (lfPush_of detNZ_holds hL) lfFib_holds hU hC
end PI.AprimeInfW
