-- Prove2me | Definitions.hex_88.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegOneLeftCompSelf
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegOneLeftCompSelf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:35:26.042706+00:00
-- url     : https://prove2.me/theorems/882b6ad7-04db-51b3-9ed0-6452ef0ad42a
-- title:
--   Neg One Left Comp Self
-- statement:
--   Definitions and structural lemmas for Neg One Left Comp Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegOneLeftCompSelf.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_92.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExistsAmpleClassStatement
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianVarietyAmpleClassAddStatement
import Definitions.hex_5b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianVarietyAmpleClassPullbackOfIsFiniteStatement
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


