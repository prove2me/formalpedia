-- Prove2me | Definitions.hex_d3.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionCountLogTwistContinuityAbove
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionCountLogTwistContinuityAbove
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:55:08.041096+00:00
-- url     : https://prove2.me/theorems/d314a975-1a7a-573c-a1a4-adedd49c4b82
-- title:
--   Small Section Count Log Twist Continuity Above
-- statement:
--   Definitions and structural lemmas for Small Section Count Log Twist Continuity Above, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallSectionCountLogTwistContinuityAbove.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_94.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogNcardSeminormBallExpSmallLeStatement
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSeminormBallFamilySectionBallsStatement
import Definitions.hex_b9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCountNearbyPowersSecondBundleLeStatement
import Definitions.hex_b3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairSectionBallFiniteStatement
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSmallSectionsMulLeQuotientPowerTwistStatement
import Definitions.hex_4a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSectionBallOfMulSmallSectionPowTwistStatement
import Definitions.hex_4b.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCountTwistExpRadiusLePowSuccStatement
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


