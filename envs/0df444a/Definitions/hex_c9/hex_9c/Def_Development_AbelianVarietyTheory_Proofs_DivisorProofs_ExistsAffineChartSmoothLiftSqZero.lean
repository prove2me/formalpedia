-- Prove2me | Definitions.hex_c9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartSmoothLiftSqZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartSmoothLiftSqZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T06:20:32.639685+00:00
-- url     : https://prove2.me/theorems/c99cbb92-aeef-5293-981f-763f06786210
-- title:
--   Exists Affine Chart Smooth Lift Sq Zero
-- statement:
--   Definitions and structural lemmas for Exists Affine Chart Smooth Lift Sq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineChartSmoothLiftSqZero.lean

import Definitions.hex_47.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThickId
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardSmoothLiftOverSqZeroThickening
import Definitions.hex_c0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCohomologyIsoPresentedCrystal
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LBLift
end GlobalTheory.LBLift


