-- Prove2me | Definitions.hex_19.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H2StructureBaseChangeExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_H2StructureBaseChangeExtension
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T10:23:00.449262+00:00
-- url     : https://prove2.me/theorems/19885285-4fa5-522a-8285-4d91b07ec80a
-- title:
--   H2 Structure Base Change Extension
-- statement:
--   Definitions and structural lemmas for H2 Structure Base Change Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H2StructureBaseChangeExtension.lean

import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_b7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineHomOfIsPullback
import Definitions.hex_9e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpensPreimageEqOfSqZeroAugmentationStatement
import Definitions.hex_9d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeSectionsComparisonHomBijectiveStatement
import Definitions.hex_54.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictStructureSheafAffineBasisPull2BijectiveStatement
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section


