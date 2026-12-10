-- Prove2me | Definitions.hex_a9.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleLiftObstruction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleLiftObstruction
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T10:26:25.348595+00:00
-- url     : https://prove2.me/theorems/a97c6a25-f73f-56b2-9a03-f4c4ca61cf2c
-- title:
--   Exists Line Bundle Lift Obstruction
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Lift Obstruction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleLiftObstruction.lean

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_bc.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyRestrictBasisExtendedBijectiveStatement
import Definitions.hex_48.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiplicativeOneCocycleOpensOfIsLineBundleFraStatement
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFrameThinAffineBasisStatement
import Definitions.hex_40.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitCocycleLiftObstructionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LBObs.ObEx
end GlobalTheory.LBObs.ObEx


