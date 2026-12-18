-- Prove2me | Definitions.hex_15.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreUniformisedFibrewiseNonvanishingSection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreUniformisedFibrewiseNonvanishingSection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:40:42.210681+00:00
-- url     : https://prove2.me/theorems/15645e06-d09d-5b81-b353-2523fbe6e8a7
-- title:
--   Pre Uniformised Fibrewise Nonvanishing Section
-- statement:
--   Definitions and structural lemmas for Pre Uniformised Fibrewise Nonvanishing Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreUniformisedFibrewiseNonvanishingSection.lean

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalNormalDomain
import Definitions.hex_ed.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDVRComparisonPreUniformisedStatement
import Definitions.hex_8c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoefficientDataOfNonzeroSectionStatement
import Definitions.hex_93.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionQuotientOfExpansionDvdStatement
import Definitions.hex_3b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNonzeroLocusOfWeightZeroExpansionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


