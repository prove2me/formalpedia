-- Prove2me | solution 1 for GlobalTheory.T.hermLineBundleGeometricDegree_nonneg_of_semiPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:12:56.20823+00:00
-- url     : https://prove2.me/submissions/c5d4f72e-30a5-4d70-94fc-4df3a61407eb

import Mathlib
import Definitions.hex_33.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundleGeometricDegreeNonnegOfSemiPos
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_e7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundleGeometricDegreeNonnegOfSemiPosStatement
import Theorems.hex_d5.hex_8f.Thm_GlobalTheory_HSNef_gdeg_nonneg_of_semiPos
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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Sp k) (D : ℕ), IsArithVar p D → ∀ L : HermLB p, L.SemiPos D → 0 ≤ gdeg L D := by
  first | exact @GlobalTheory.HSNef.gdeg_nonneg_of_semiPos | exact GlobalTheory.HSNef.gdeg_nonneg_of_semiPos | (intros; apply GlobalTheory.HSNef.gdeg_nonneg_of_semiPos <;> assumption)
end _root_.GlobalTheory.T
