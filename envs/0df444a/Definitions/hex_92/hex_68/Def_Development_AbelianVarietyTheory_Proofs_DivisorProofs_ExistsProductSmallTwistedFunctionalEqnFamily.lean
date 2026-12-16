-- Prove2me | Definitions.hex_92.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductSmallTwistedFunctionalEqnFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductSmallTwistedFunctionalEqnFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:01:31.401486+00:00
-- url     : https://prove2.me/theorems/9268a19a-c61e-5cb1-bb29-86486399d42b
-- title:
--   Exists Product Small Twisted Functional Eqn Family
-- statement:
--   Definitions and structural lemmas for Exists Product Small Twisted Functional Eqn Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsProductSmallTwistedFunctionalEqnFamily.lean

import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedExpansionMulOfMemberProductsStatement
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRelationMulOfRelatedPairsStatement
import Definitions.hex_9d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeProductTwistedSectionsVanishingStatement
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumTwistedSectionFamilyTendsToZeroStatement
import Definitions.hex_02.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedExpansionAdicSumsAdmissibleBaseStatement
import Definitions.hex_d5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFunctionalEquationOfAdicSumTermwiseStatement
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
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


