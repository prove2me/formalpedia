-- Prove2me | Definitions.hex_f0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogSupNormLowerBoundPrincipalLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogSupNormLowerBoundPrincipalLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T20:21:58.138791+00:00
-- url     : https://prove2.me/theorems/f0d0f92a-ad30-5196-9249-ad3dfad442be
-- title:
--   Mean Log Sup Norm Lower Bound Principal Level
-- statement:
--   Definitions and structural lemmas for Mean Log Sup Norm Lower Bound Principal Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanLogSupNormLowerBoundPrincipalLevel.lean

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_79.hex_27.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogSupNormLowerBoundOfCoreLaws
import Definitions.hex_11.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SupNormDefiniteOnCuspFormsGoodEmbedding
import Definitions.hex_78.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualDataTransvectionPrincipalLevelStatement
import Definitions.hex_78.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWeightSpreadLeExponentNormAddStatement
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_b3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogSupNormLowerBoundCmFrameNonvanishingStatement
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo
open scoped ENNReal
namespace GlobalTheory
end GlobalTheory


