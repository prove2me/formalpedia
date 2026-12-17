-- Prove2me | Definitions.hex_90.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointUniqueAdditiveScalar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointUniqueAdditiveScalar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:34:40.500881+00:00
-- url     : https://prove2.me/theorems/9006fa54-1b2f-5727-b2ed-82c408f7ac9b
-- title:
--   Adjoint Unique Additive Scalar
-- statement:
--   Definitions and structural lemmas for Adjoint Unique Additive Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointUniqueAdditiveScalar.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyMumfordClassMulLeftStatement
import Definitions.hex_fb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyMumfordClassBilinearStatement
import Definitions.hex_d8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyMumfordClassSymmNaturalAdditiveStatement
import Definitions.hex_7a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMumfordClassEqZeroAmpleStatement
import Definitions.hex_50.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricPointsDivisible
import Definitions.hex_ff.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyHomExtPoints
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
namespace GlobalTheory.AV.AbVar.AdjCalc
variable {K : Type} [Field K]
end GlobalTheory.AV.AbVar.AdjCalc


