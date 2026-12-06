-- Prove2me | Definitions.hex_87.hex_4a.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_EFinal
-- name    : CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_EFinal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:13:00.264233+00:00
-- url     : https://prove2.me/theorems/874abcaf-578b-5a65-951b-81ea9c136e9d
-- title:
--   EFinal
-- statement:
--   Definitions and structural lemmas for EFinal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/EFinal.lean

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_e3.hex_f0.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_WeilPairJ
import Definitions.hex_d8.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyFinal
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open scoped InnerProductSpace ENNReal
namespace Formalism.L2.SG.RealObj.EnergyFinal
namespace BM
end BM
end Formalism.L2.SG.RealObj.EnergyFinal


