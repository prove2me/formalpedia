-- Prove2me | Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExistsDualPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExistsDualPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:23:29.927323+00:00
-- url     : https://prove2.me/theorems/74c2c41d-bd5b-5f62-a6ed-6979d7fe240b
-- title:
--   Abelian Variety Exists Dual Pair
-- statement:
--   Definitions and structural lemmas for Abelian Variety Exists Dual Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyExistsDualPair.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualAbelianSchemeExistsBiduality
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
namespace GlobalTheory.AV
end GlobalTheory.AV


