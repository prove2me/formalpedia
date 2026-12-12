-- Prove2me | Definitions.hex_91.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareClassAdditiveInDualVariable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareClassAdditiveInDualVariable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:41:13.737672+00:00
-- url     : https://prove2.me/theorems/91b56b39-39bd-5df8-9aa0-5c81479c0957
-- title:
--   Poincare Class Additive In Dual Variable
-- statement:
--   Definitions and structural lemmas for Poincare Class Additive In Dual Variable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareClassAdditiveInDualVariable.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_a8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdditiveSwapOfIsDual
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


