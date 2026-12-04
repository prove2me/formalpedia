-- Prove2me | Definitions.hex_97.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPullbackTeichmullerLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPullbackTeichmullerLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:54:13.596333+00:00
-- url     : https://prove2.me/theorems/9742d3df-fd17-5838-9b84-61d01e7be839
-- title:
--   Quasi Logarithm Pullback Teichmuller Lift
-- statement:
--   Definitions and structural lemmas for Quasi Logarithm Pullback Teichmuller Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmPullbackTeichmullerLift.lean

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalTwoGroupsRulesStatement
import Definitions.hex_9a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubSubstIntegralOfIntegralDifferentialStatement
import Definitions.hex_c5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstMemIntegralDifferentialSubmoduleStatement
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesReductionModPrimeRulesStatement
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralReducingToMvPowerSeriesSubstStatement
import Definitions.hex_ab.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstLeadingOfAgreeDegreeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
namespace GlobalTheory.KatzPull
open GlobalTheory.Katz
end GlobalTheory.KatzPull


