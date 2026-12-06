-- Prove2me | Definitions.hex_d4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KroneckerCharacterFrameThird
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KroneckerCharacterFrameThird
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:21:20.024404+00:00
-- url     : https://prove2.me/theorems/d42b1655-f823-5e83-8ffd-548c91c6c58b
-- title:
--   Kronecker Character Frame Third
-- statement:
--   Definitions and structural lemmas for Kronecker Character Frame Third, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KroneckerCharacterFrameThird.lean

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_b3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogSupNormLowerBoundCmFrameNonvanishingStatement
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_98.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KroneckerCharacterFrameSecondStatement
import Definitions.hex_46.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneTorusClassNumberBoundProofStatement
import Definitions.hex_c5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassBoundOfTamagawaUnitaryStatement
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


