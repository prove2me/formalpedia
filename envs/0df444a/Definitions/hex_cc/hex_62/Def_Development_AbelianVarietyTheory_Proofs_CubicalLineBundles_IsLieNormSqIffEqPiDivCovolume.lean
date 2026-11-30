-- Prove2me | Definitions.hex_cc.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieNormSqIffEqPiDivCovolume
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieNormSqIffEqPiDivCovolume
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:00:20.490444+00:00
-- url     : https://prove2.me/theorems/cc62bd04-8ce8-535f-a0be-00c7caab55b7
-- title:
--   Is Lie Norm Sq Iff Eq Pi Div Covolume
-- statement:
--   Definitions and structural lemmas for Is Lie Norm Sq Iff Eq Pi Div Covolume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/IsLieNormSqIffEqPiDivCovolume.lean

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_d0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformisationTangentUnimodularRiemanStatement
import Definitions.hex_8a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPrincipalDimOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
namespace GlobalTheory
end GlobalTheory


