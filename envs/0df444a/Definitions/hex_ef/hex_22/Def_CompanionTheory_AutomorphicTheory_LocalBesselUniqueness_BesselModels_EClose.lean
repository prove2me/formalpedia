-- Prove2me | Definitions.hex_ef.hex_22.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_EClose
-- name    : CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_EClose
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T21:13:45.180479+00:00
-- url     : https://prove2.me/theorems/ef223040-2956-510d-af0d-2bf39a420ea9
-- title:
--   EClose
-- statement:
--   Definitions and structural lemmas for EClose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/EClose.lean

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_87.hex_4a.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_EFinal
import Definitions.hex_03.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyConvClose
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.S.Pv.ConvG
open scoped InnerProductSpace ENNReal
namespace Formalism.L2.SG.RealObj.EnergyConvJ
namespace BM
end BM
end Formalism.L2.SG.RealObj.EnergyConvJ


