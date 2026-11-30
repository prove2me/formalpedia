-- Prove2me | Definitions.hex_e9.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FundamentalDomainOfCompactOpen
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FundamentalDomainOfCompactOpen
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:26:44.011052+00:00
-- url     : https://prove2.me/theorems/e9d49bf3-a5a4-5696-95f2-8cc7c2e56d3e
-- title:
--   Fundamental Domain Of Compact Open
-- statement:
--   Definitions and structural lemmas for Fundamental Domain Of Compact Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/FundamentalDomainOfCompactOpen.lean

import Definitions.hex_1e.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_UnipotentFundamentalDomain
import Definitions.hex_b2.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NRatBridgeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Set
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open scoped TensorProduct
namespace MassDataMassesW
section Level
variable {D : D7} (X : HidaSetting D)
end Level
end MassDataMassesW


