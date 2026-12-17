-- Prove2me | Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomToDualOfMumfordClass
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomToDualOfMumfordClass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:40:10.287008+00:00
-- url     : https://prove2.me/theorems/1fb0bd57-1cd4-5095-81b9-c0132663aa59
-- title:
--   Exists Hom To Dual Of Mumford Class
-- statement:
--   Definitions and structural lemmas for Exists Hom To Dual Of Mumford Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomToDualOfMumfordClass.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_eb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BiadditiveClassEqPoincarePullbackUniqueHomStatement
import Definitions.hex_7a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMumfordClassEqZeroAmpleStatement
import Definitions.hex_b0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffFiniteKerStatement
import Definitions.hex_b0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfIsFiniteOfDimEqAbelianVarietyHomStatement
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyMumfordClassMulLeftStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AV.AbVar
variable {K : Type} [Field K]
end GlobalTheory.AV.AbVar


