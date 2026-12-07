-- Prove2me | Definitions.hex_fc.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSectionBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSectionBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:54:42.495996+00:00
-- url     : https://prove2.me/theorems/fcb88316-d103-5b2a-a457-3cbcddb4d405
-- title:
--   Boundary Potential Section Bound
-- statement:
--   Definitions and structural lemmas for Boundary Potential Section Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPotentialSectionBound.lean

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPshExhaustionWeightsStatement
import Definitions.hex_a2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSumIntegralLeMongeAmpereStatement
import Definitions.hex_b9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshPullbackHolomorphicStatement
import Definitions.hex_0f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSectionStatement
import Definitions.hex_a3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereExhaustionLimitStatement
import Definitions.hex_91.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogResidueChernBoundProjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
namespace GlobalTheory.LogResInt
end GlobalTheory.LogResInt


