-- Prove2me | Definitions.hex_f6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmplePullbackIntersectionDegreePosOfNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmplePullbackIntersectionDegreePosOfNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:39:36.385305+00:00
-- url     : https://prove2.me/theorems/f67c046b-ba2e-5713-84be-d1f779a01d8a
-- title:
--   Ample Pullback Intersection Degree Pos Of Ne Zero
-- statement:
--   Definitions and structural lemmas for Ample Pullback Intersection Degree Pos Of Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmplePullbackIntersectionDegreePosOfNeZero.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_2f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffectiveDivisorPosDegreeAmpleClassStatement
import Definitions.hex_80.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPullbackAmpleVanishingOriginStatement
import Definitions.hex_f5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberMultilinearSymmStatement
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
namespace GlobalTheory.AV.AbVar
end GlobalTheory.AV.AbVar


