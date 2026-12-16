-- Prove2me | Definitions.hex_39.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivisorsDoubleFlagSpace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivisorsDoubleFlagSpace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:56:15.667488+00:00
-- url     : https://prove2.me/theorems/3904ac6d-71e8-53ab-83a2-3f344c287440
-- title:
--   Exists Divisors Double Flag Space
-- statement:
--   Definitions and structural lemmas for Exists Divisors Double Flag Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDivisorsDoubleFlagSpace.lean

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_4e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDivisorPullbackOfDominantStatement
import Definitions.hex_4c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCartierLocalEquationDiagonalOfAdaptedFrameStatement
import Definitions.hex_90.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitStalkTransitionPulledBackFlagFramesStatement
import Definitions.hex_e0.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorTwoByTwoTriangularProductStatement
import Definitions.hex_7f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostLowerTriangularDiagMinorIsUnitStatement
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicMatrixFamilyDiagIsUnitStatement
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRangeDiagonalOfNotUnitTransitionEntryStatement
import Definitions.hex_27.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotIsUnitOffDiagonalTransitionOnCommonSectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
namespace GlobalTheory.FlagPush.DivOn
end GlobalTheory.FlagPush.DivOn


