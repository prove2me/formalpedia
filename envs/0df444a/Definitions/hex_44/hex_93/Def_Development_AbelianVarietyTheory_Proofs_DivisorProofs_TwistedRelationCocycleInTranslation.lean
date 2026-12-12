-- Prove2me | Definitions.hex_44.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRelationCocycleInTranslation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRelationCocycleInTranslation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:44:52.245025+00:00
-- url     : https://prove2.me/theorems/44936684-fc78-5777-b4be-a585dff8e84e
-- title:
--   Twisted Relation Cocycle In Translation
-- statement:
--   Definitions and structural lemmas for Twisted Relation Cocycle In Translation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedRelationCocycleInTranslation.lean

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_e0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFunctionalEquationBundleTrivialAbelianParStatement
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFactorExistsUniqueConstMulIntegralGeneratStatement
import Definitions.hex_e6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedTwistedFactorValueAtLatticePointStatement
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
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


