-- Prove2me | Definitions.hex_bd.hex_59.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_CMGood
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_CMGood
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T04:35:13.432719+00:00
-- url     : https://prove2.me/theorems/bd59e3eb-bfe4-539a-b799-478d9b397edd
-- title:
--   CMGood
-- statement:
--   Definitions and structural lemmas for CMGood, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GoodReduction/CMGood.lean

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_a5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionUnramifiedImpTateModuleAndInfinite
import Definitions.hex_6d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGaloisImagesCommuteOfComplexMultiplicaStatement
import Definitions.hex_d9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExponentInertiaTateModuleFiniteResidueStatement
import Definitions.hex_dc.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageTateModuleOfBoundedExponentCommStatement
import Definitions.hex_94.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAbelianVarietyTorsionSepClosedStatement
import Definitions.hex_6c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialGoodReductionOfNeronOggShafarevich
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
namespace UpperTheory.Lit
end UpperTheory.Lit


