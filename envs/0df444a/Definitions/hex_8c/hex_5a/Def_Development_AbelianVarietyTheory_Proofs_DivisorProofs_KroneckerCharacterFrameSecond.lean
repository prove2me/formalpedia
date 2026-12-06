-- Prove2me | Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KroneckerCharacterFrameSecond
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KroneckerCharacterFrameSecond
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:14:42.792393+00:00
-- url     : https://prove2.me/theorems/8c5a0c2a-0390-5683-ba3a-609e1bc2d018
-- title:
--   Kronecker Character Frame Second
-- statement:
--   Definitions and structural lemmas for Kronecker Character Frame Second, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KroneckerCharacterFrameSecond.lean

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_b3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogSupNormLowerBoundCmFrameNonvanishingStatement
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_0a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KroneckerCharacterFrameFirstStatement
import Definitions.hex_c3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsFiniteDimensionalStatement
import Definitions.hex_b9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxSlopeSqLeOfNoShortVectorStatement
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
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.LamMuMax
end GlobalTheory.LamMuMax


