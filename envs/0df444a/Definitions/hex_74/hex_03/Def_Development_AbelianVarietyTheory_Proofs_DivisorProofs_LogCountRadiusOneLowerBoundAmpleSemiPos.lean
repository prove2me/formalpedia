-- Prove2me | Definitions.hex_74.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCountRadiusOneLowerBoundAmpleSemiPos
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCountRadiusOneLowerBoundAmpleSemiPos
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T05:44:51.326488+00:00
-- url     : https://prove2.me/theorems/7403401c-1d17-5a42-9ec9-e9b403c75aa3
-- title:
--   Log Count Radius One Lower Bound Ample Semi Pos
-- statement:
--   Definitions and structural lemmas for Log Count Radius One Lower Bound Ample Semi Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogCountRadiusOneLowerBoundAmpleSemiPos.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_88.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLogNcardSeminormBallOneGe
import Definitions.hex_67.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSeminormBallFamilySectionBalls
import Definitions.hex_b3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairSectionBallFiniteStatement
import Definitions.hex_d1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleArithHilbertSamuelLargeRadiusPairStatement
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


