-- Prove2me | Definitions.hex_fd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoSmulPullbackSymmetricClassIntegralCombination
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoSmulPullbackSymmetricClassIntegralCombination
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:02:04.012657+00:00
-- url     : https://prove2.me/theorems/fdddd729-be8c-522a-b782-ed9b68549920
-- title:
--   Two Smul Pullback Symmetric Class Integral Combination
-- statement:
--   Definitions and structural lemmas for Two Smul Pullback Symmetric Class Integral Combination, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoSmulPullbackSymmetricClassIntegralCombination.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_fb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyMumfordClassBilinearStatement
import Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordClassSymmetricPullbackQuadraticStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AV.QuadSum
variable {K : Type} [Field K]
end GlobalTheory.AV.QuadSum


