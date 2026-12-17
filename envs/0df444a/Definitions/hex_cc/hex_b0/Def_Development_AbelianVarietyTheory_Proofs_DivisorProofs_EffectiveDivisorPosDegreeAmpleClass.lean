-- Prove2me | Definitions.hex_cc.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffectiveDivisorPosDegreeAmpleClass
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffectiveDivisorPosDegreeAmpleClass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:32:11.699983+00:00
-- url     : https://prove2.me/theorems/ccb014b6-b917-5390-b428-f178fb31cab9
-- title:
--   Effective Divisor Pos Degree Ample Class
-- statement:
--   Definitions and structural lemmas for Effective Divisor Pos Degree Ample Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EffectiveDivisorPosDegreeAmpleClass.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_4c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIntersectionEqLineBundleIntersectiStatement
import Definitions.hex_b0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyAmpleClassCechPicardClassIffAmple
import Definitions.hex_1a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIsIntegralNoetherianCompact
import Definitions.hex_67.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqDim
import Definitions.hex_cd.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrHomEqAndIsProjOver
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberGlobalSectionEqSumCycle
import Definitions.hex_2f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberZeroSmallImage
import Definitions.hex_cb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumMultResCycIndicatorSymm
import Definitions.hex_d2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimClosureOfCoheightField
import Definitions.hex_e5.hex_c0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_NefEffectiveCones_EventuallyEvalNegOfCoeffNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AV.EffPos
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.Cartier
end GlobalTheory.AV.EffPos
namespace GlobalTheory.AV.EffPos
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.Cartier
end GlobalTheory.AV.EffPos


