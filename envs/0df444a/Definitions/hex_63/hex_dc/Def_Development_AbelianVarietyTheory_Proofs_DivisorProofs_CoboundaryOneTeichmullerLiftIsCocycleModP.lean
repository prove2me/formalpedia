-- Prove2me | Definitions.hex_63.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryOneTeichmullerLiftIsCocycleModP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryOneTeichmullerLiftIsCocycleModP
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T22:52:01.352991+00:00
-- url     : https://prove2.me/theorems/63dc26d3-e14d-547d-bcc2-e9957efc65af
-- title:
--   Coboundary One Teichmuller Lift Is Cocycle Mod P
-- statement:
--   Definitions and structural lemmas for Coboundary One Teichmuller Lift Is Cocycle Mod P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoboundaryOneTeichmullerLiftIsCocycleModP.lean

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalTwoGroupsRulesStatement
import Definitions.hex_cd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOneStatement
import Definitions.hex_9a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubSubstIntegralOfIntegralDifferentialStatement
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesReductionModPrimeRulesStatement
import Definitions.hex_6f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionCommutesFormalGroupLawCoboundariesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
namespace GlobalTheory.Katz
end GlobalTheory.Katz


