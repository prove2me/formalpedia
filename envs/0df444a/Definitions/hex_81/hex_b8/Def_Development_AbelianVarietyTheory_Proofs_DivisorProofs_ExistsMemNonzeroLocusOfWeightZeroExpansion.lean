-- Prove2me | Definitions.hex_81.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNonzeroLocusOfWeightZeroExpansion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNonzeroLocusOfWeightZeroExpansion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:48:27.774301+00:00
-- url     : https://prove2.me/theorems/81b89cc5-ed39-504a-99c7-cdc4fa91f88a
-- title:
--   Exists Mem Nonzero Locus Of Weight Zero Expansion
-- statement:
--   Definitions and structural lemmas for Exists Mem Nonzero Locus Of Weight Zero Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemNonzeroLocusOfWeightZeroExpansion.lean

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalNormalDomain
import Definitions.hex_51.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGen
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_45.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNzOfPolAt
import Definitions.hex_b5.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiRelOfExpT
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonzeroOnClosedFibreCompleteLocal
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
namespace GlobalTheory.PreUTheta
end GlobalTheory.PreUTheta


