-- Prove2me | Definitions.hex_32.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CancelOfSurjectiveAbelianVarietyHom
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CancelOfSurjectiveAbelianVarietyHom
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:36:25.870009+00:00
-- url     : https://prove2.me/theorems/32c4df0d-0128-55b0-84a5-4410986cad44
-- title:
--   Cancel Of Surjective Abelian Variety Hom
-- statement:
--   Definitions and structural lemmas for Cancel Of Surjective Abelian Variety Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CancelOfSurjectiveAbelianVarietyHom.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_6c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIsIntegralNoetherianCompactStatement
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


