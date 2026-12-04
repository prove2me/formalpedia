-- Prove2me | Definitions.hex_9e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxMonomialFamilyProdMemNormBallOfExponentLt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxMonomialFamilyProdMemNormBallOfExponentLt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:49:56.221691+00:00
-- url     : https://prove2.me/theorems/9efa9ba0-2f0c-5dc6-987e-611fd4604546
-- title:
--   Box Monomial Family Prod Mem Norm Ball Of Exponent Lt
-- statement:
--   Definitions and structural lemmas for Box Monomial Family Prod Mem Norm Ball Of Exponent Lt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxMonomialFamilyProdMemNormBallOfExponentLt.lean

import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_d1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairSectionsMulMemNormMul
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
namespace GlobalTheory.HSNef.BoxProd
variable {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}
end GlobalTheory.HSNef.BoxProd


