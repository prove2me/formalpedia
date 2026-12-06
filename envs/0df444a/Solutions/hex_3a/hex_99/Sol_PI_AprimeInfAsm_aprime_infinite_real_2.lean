-- Prove2me | solution 2 for PI.AprimeInfAsm.aprime_infinite_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:29:41.063579+00:00
-- url     : https://prove2.me/submissions/84eab875-0322-4d20-9cc1-a959da48ca1e

import Mathlib
import Definitions.hex_e3.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_Assembly
import Definitions.hex_40.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensExEnd
import Definitions.hex_be.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NuBridge
import Definitions.hex_c5.hex_db.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AprimeInf
import Theorems.hex_7f.hex_97.Thm_PI_AprimeInfAsm_aprimeInf_of_hinfCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AprimeInfAsm
open PI.AprimeInfW
namespace PI.AprimeInfAsm
theorem _root_.solution (hC : MassDataMassesW.HinfCompact) (hV : GaugeVolUD) : Formalism.L2.SG.Pf.NcReal.AprimeInf :=
  aprimeInf_of_hinfCompact hC hV
end PI.AprimeInfAsm
