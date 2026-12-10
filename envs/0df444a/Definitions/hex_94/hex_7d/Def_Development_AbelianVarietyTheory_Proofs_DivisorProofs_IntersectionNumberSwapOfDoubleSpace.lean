-- Prove2me | Definitions.hex_94.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberSwapOfDoubleSpace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberSwapOfDoubleSpace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T16:59:21.280257+00:00
-- url     : https://prove2.me/theorems/947d6f0b-21d3-52a1-8dae-b2e33e3b88b3
-- title:
--   Intersection Number Swap Of Double Space
-- statement:
--   Definitions and structural lemmas for Intersection Number Swap Of Double Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberSwapOfDoubleSpace.lean

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_30.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearFormAntisymmOfDoublePointSymmMultilinearStatement
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolyEqZeroOfIsHomogeneousNeDimStatement
import Definitions.hex_27.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntersectionFormPicardDoubleSpaceStatement
import Definitions.hex_de.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackDimSuccDivisorsEqZeroStatement
import Definitions.hex_20.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumConsEqMulOfEffectiveDivisorSuppSectionStatement
import Definitions.hex_dc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleSpaceSectionIntersectionNumberEqBaseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
namespace GlobalTheory.FlagPush.Dbl
end GlobalTheory.FlagPush.Dbl


