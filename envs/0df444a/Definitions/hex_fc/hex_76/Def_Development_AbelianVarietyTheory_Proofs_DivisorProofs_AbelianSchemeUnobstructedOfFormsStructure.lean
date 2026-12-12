-- Prove2me | Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeUnobstructedOfFormsStructure
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeUnobstructedOfFormsStructure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:40:53.425074+00:00
-- url     : https://prove2.me/theorems/fc767f25-3a79-546d-8aeb-9c5131a15b88
-- title:
--   Abelian Scheme Unobstructed Of Forms Structure
-- statement:
--   Definitions and structural lemmas for Abelian Scheme Unobstructed Of Forms Structure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeUnobstructedOfFormsStructure.lean

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_83.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothLiftAbelianSchemeSquareZeroStatement
import Definitions.hex_9d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicationLiftsSquareZeroSmoothLiftStatement
import Definitions.hex_6b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionLiftSmoothNilpotentThickening
import Definitions.hex_08.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrpObjIsAbelianSchemeSmoothLiftNilpotent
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
namespace GlobalTheory.Obs
end GlobalTheory.Obs


