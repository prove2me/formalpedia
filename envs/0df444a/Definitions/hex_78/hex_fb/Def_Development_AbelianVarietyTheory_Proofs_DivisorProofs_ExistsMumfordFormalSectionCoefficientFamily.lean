-- Prove2me | Definitions.hex_78.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordFormalSectionCoefficientFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordFormalSectionCoefficientFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:42:36.147991+00:00
-- url     : https://prove2.me/theorems/78fbd81e-b239-53e9-a623-fd9ffcfbf21b
-- title:
--   Exists Mumford Formal Section Coefficient Family
-- statement:
--   Definitions and structural lemmas for Exists Mumford Formal Section Coefficient Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMumfordFormalSectionCoefficientFamily.lean

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_05.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTermsMumfordFormalSectionTranslatesStatement
import Definitions.hex_28.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRelationCocycleInTranslationStatement
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumTwistedSectionFamilyTendsToZeroStatement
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
namespace GlobalTheory.MumCoef
end GlobalTheory.MumCoef


