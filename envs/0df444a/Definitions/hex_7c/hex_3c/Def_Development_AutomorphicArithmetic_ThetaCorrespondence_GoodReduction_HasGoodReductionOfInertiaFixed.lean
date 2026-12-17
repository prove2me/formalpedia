-- Prove2me | Definitions.hex_7c.hex_3c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_HasGoodReductionOfInertiaFixed
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_HasGoodReductionOfInertiaFixed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:33:09.458497+00:00
-- url     : https://prove2.me/theorems/7c3cc19e-5ebd-5713-81f9-6fbaa1e7b4de
-- title:
--   Has Good Reduction Of Inertia Fixed
-- statement:
--   Definitions and structural lemmas for Has Good Reduction Of Inertia Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GoodReduction/HasGoodReductionOfInertiaFixed.lean

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_d3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrCongrOfResidueFixedByDecompositionStatement
import Definitions.hex_e3.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingFixedFieldInertiaStatement
import Definitions.hex_d9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOfValuationRingFixedFieldInertiaStatement
import Definitions.hex_de.hex_aa.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_ExistsSchemeModelDescentUnramified
import Definitions.hex_a3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGoodReductionOfUnramifiedAbelianSchemeModelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
namespace UpperTheory.Lit.Nos.C5
open GlobalTheory
end UpperTheory.Lit.Nos.C5


