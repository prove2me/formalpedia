-- Prove2me | Definitions.hex_22.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSmallSectionsMulLeQuotientPowerTwist
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSmallSectionsMulLeQuotientPowerTwist
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T05:46:25.501226+00:00
-- url     : https://prove2.me/theorems/223047cb-8f65-5a69-9f90-74d2d7c598c0
-- title:
--   Encard Small Sections Mul Le Quotient Power Twist
-- statement:
--   Definitions and structural lemmas for Encard Small Sections Mul Le Quotient Power Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSmallSectionsMulLeQuotientPowerTwist.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_e7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardMulLeOfQuotEmbed
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSeminormBallFamilySectionBallsStatement
import Definitions.hex_a0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairSectionsMulMemNormMulStatement
import Definitions.hex_aa.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermPairPowSectionMemAndNormPowStatement
import Definitions.hex_b9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowMemSectionsOfMulPowMemTwistedStatement
import Definitions.hex_b3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairSectionBallFiniteStatement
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
set_option autoImplicit false
namespace GlobalTheory.HSNef
end GlobalTheory.HSNef


