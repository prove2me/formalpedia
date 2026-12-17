-- Prove2me | Definitions.hex_de.hex_aa.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_ExistsSchemeModelDescentUnramified
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_ExistsSchemeModelDescentUnramified
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:54:21.306183+00:00
-- url     : https://prove2.me/theorems/deaac3ae-23c8-5224-ac71-60879c432fef
-- title:
--   Exists Scheme Model Descent Unramified
-- statement:
--   Definitions and structural lemmas for Exists Scheme Model Descent Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GoodReduction/ExistsSchemeModelDescentUnramified.lean

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_ad.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentIntegralStructureStatement
import Definitions.hex_ad.hex_3f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_ExistsCompatibleProjectiveEmbeddings
import Definitions.hex_96.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExtendsUnramifiedStatement
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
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
namespace UpperTheory.Lit.Nos.C4
open GlobalTheory
end UpperTheory.Lit.Nos.C4


