-- Prove2me | Definitions.hex_39.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackIntegralExpansionFormalEndomorphis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackIntegralExpansionFormalEndomorphis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:00:43.550135+00:00
-- url     : https://prove2.me/theorems/396442d1-cd0b-5ab9-913e-afaec8495197
-- title:
--   Exists Pullback Integral Expansion Formal Endomorphis
-- statement:
--   Definitions and structural lemmas for Exists Pullback Integral Expansion Formal Endomorphis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPullbackIntegralExpansionFormalEndomorphis.lean

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_5d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisedTwistedIotaGeneratorStatement
import Definitions.hex_a7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionPullbackFormalEndomorphismTermwiseStatement
import Definitions.hex_74.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRelationPullbackOfIntegralThetaFunctionalStatement
import Definitions.hex_eb.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackTwistedSectionVanishingStatement
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumTwistedSectionFamilyTendsToZeroStatement
import Definitions.hex_02.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedExpansionAdicSumsAdmissibleBaseStatement
import Definitions.hex_d5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFunctionalEquationOfAdicSumTermwiseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam
namespace GlobalTheory.TwFam
end GlobalTheory.TwFam


