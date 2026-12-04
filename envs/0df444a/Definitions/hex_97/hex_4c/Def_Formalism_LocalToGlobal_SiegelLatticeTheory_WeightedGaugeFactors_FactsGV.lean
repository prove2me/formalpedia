-- Prove2me | Definitions.hex_97.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsGV
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsGV
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T06:15:44.743502+00:00
-- url     : https://prove2.me/theorems/974ce384-b102-51a2-a977-d4082da9c3f3
-- title:
--   Facts GV
-- statement:
--   Definitions and structural lemmas for Facts GV, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/WeightedGaugeFactors/FactsGV.lean

import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
import Definitions.hex_79.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockGrp
import Theorems.hex_f5.hex_37.Thm_Formalism_L2_SG_Pf_GV_gaugeVolU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.L2.SG.OwnFacts
instance factGaugeVol : Fact PI.AprimeInfW.GaugeVolUD := ⟨fun k => Formalism.L2.SG.Pf.GV.gaugeVolU k⟩
end Formalism.L2.SG.OwnFacts


