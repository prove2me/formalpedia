-- Prove2me | Definitions.hex_ec.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNonzeroPairSectionOfAmple
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNonzeroPairSectionOfAmple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:25:09.872845+00:00
-- url     : https://prove2.me/theorems/ecb502eb-3a71-5bc2-91e9-ffc612725829
-- title:
--   Exists Pos Nonzero Pair Section Of Ample
-- statement:
--   Definitions and structural lemmas for Exists Pos Nonzero Pair Section Of Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosNonzeroPairSectionOfAmple.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianRepresentativeIntegerCombinationStatement
import Definitions.hex_a7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionAmpleTwistNonvanishingFiniteSet
import Definitions.hex_dc.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentedBundleSectionsRationalFunctionsDict
import Definitions.hex_2c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentsBaseBundlesAndTrivial
import Definitions.hex_f5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermPairWithSectionsRepresentsTensor
import Definitions.hex_65.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentsHermitianLineBundlePow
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


