-- Prove2me | Definitions.hex_e7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdealThickeningImmersionOfIsPullbackSquareZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdealThickeningImmersionOfIsPullbackSquareZeroStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:45:52.713804+00:00
-- url     : https://prove2.me/theorems/e7f7a4dd-6b4b-49fb-b39a-cc0dcb66c3c5
-- title:
--   Is Ideal Thickening Immersion Of Is Pullback Square Zero Statement
-- statement:
--   Definitions and structural lemmas for Is Ideal Thickening Immersion Of Is Pullback Square Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIdealThickeningImmersionOfIsPullbackSquareZeroStatement.lean

import Mathlib
import Definitions.hex_e5.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdealThickeningImmersionOfIsPullbackSquareZero
import Definitions.hex_47.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThickId
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Obs GlobalTheory.LBLift
attribute [local instance] Over.cartesianMonoidalCategory


