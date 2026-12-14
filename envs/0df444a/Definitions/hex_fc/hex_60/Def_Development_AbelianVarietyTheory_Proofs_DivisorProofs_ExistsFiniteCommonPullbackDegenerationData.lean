-- Prove2me | Definitions.hex_fc.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCommonPullbackDegenerationData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCommonPullbackDegenerationData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:07:29.103984+00:00
-- url     : https://prove2.me/theorems/fc600594-40a0-5b0b-9dc8-1ede337b361a
-- title:
--   Exists Finite Common Pullback Degeneration Data
-- statement:
--   Definitions and structural lemmas for Exists Finite Common Pullback Degeneration Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteCommonPullbackDegenerationData.lean

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_22.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIsPullDegCompOfInjective
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_12.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsomorphismMonHomDescendsFiniteExtensionStatement
import Definitions.hex_b4.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyPullDegIdOfCommonFieldExtensionStatement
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
noncomputable section
namespace GlobalTheory.FieldDesc
open GlobalTheory.ArcPull GlobalTheory.ArcQ
open GlobalTheory.PsiEvenPull (proj)
end GlobalTheory.FieldDesc


