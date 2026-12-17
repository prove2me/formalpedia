-- Prove2me | Definitions.hex_79.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodHermPairAdaptedTwist
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodHermPairAdaptedTwist
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:48:48.971019+00:00
-- url     : https://prove2.me/theorems/795be888-3f6d-5512-9d56-d69d03d2f980
-- title:
--   Exists Good Herm Pair Adapted Twist
-- statement:
--   Definitions and structural lemmas for Exists Good Herm Pair Adapted Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodHermPairAdaptedTwist.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_43.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodHermitianLineBundlePair
import Definitions.hex_7e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalGenerationAmplePairMultiplesStatement
import Definitions.hex_1f.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsShiftSmallSectionCountRegimeFromRadiusOneStatement
import Definitions.hex_28.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftSecondBundleNormPairNormBallGenerationStatement
import Definitions.hex_78.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermPairSectionsGoodShiftSecondBundleNormPairStatement
import Definitions.hex_32.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallSectionAddMultipleAmpleAfterShiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
namespace GlobalTheory.HSNef
end GlobalTheory.HSNef


