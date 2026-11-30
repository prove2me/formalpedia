-- Prove2me | Definitions.hex_ee.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalisedMulPullIsoOrigin
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalisedMulPullIsoOrigin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:14:44.975072+00:00
-- url     : https://prove2.me/theorems/ee2e65b5-9733-54cf-b6bb-1255d552aa8c
-- title:
--   Exists Normalised Mul Pull Iso Origin
-- statement:
--   Definitions and structural lemmas for Exists Normalised Mul Pull Iso Origin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsNormalisedMulPullIsoOrigin.lean

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ThetaReal
noncomputable section
namespace GlobalTheory.ThetaReal.NormMul
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S}
end GlobalTheory.ThetaReal.NormMul
namespace GlobalTheory.ThetaReal
end GlobalTheory.ThetaReal
end


