-- Prove2me | Definitions.hex_42.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionNatural
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionNatural
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T21:56:41.65105+00:00
-- url     : https://prove2.me/theorems/42f1dbf4-f8fb-5cdc-b817-aa4e6dc525ca
-- title:
--   Line Bundle Lift Obstruction Natural
-- statement:
--   Definitions and structural lemmas for Line Bundle Lift Obstruction Natural, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleLiftObstructionNatural.lean

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c9.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonAffineRefinementAlongMorphismStatement
import Definitions.hex_74.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictPairInjective
import Definitions.hex_a2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionPairPullbackStatement
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionRefineFinerBasisStatement
import Definitions.hex_c1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionEqOfIsoStatement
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
namespace GlobalTheory.LBObs
end GlobalTheory.LBObs


