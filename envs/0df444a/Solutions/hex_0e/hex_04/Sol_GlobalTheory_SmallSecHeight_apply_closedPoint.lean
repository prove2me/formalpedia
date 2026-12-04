-- Prove2me | solution 1 for GlobalTheory.SmallSecHeight.apply_closedPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:13:43.763487+00:00
-- url     : https://prove2.me/submissions/05768c42-1b96-4972-9e7c-3ed5810074c4

import Mathlib
import Definitions.hex_55.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolHomog_f929d41cd7910941
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_c5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBound
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier
open GlobalTheory GlobalTheory.SmallSecHeight
variable {k : Type} [CommRing k] {Z : Scheme.{0}} [IsIntegral Z] {q : Z ⟶ Sp k}
namespace GlobalTheory.SmallSecHeight
theorem _root_.solution (hZ : IsArithVar q 0) (y : Sp ℂ ⟶ Z) :
    y (IsLocalRing.closedPoint ℂ) = genericPoint Z :=
  eq_genericPoint hZ (Scheme.SpecToEquivOfField ℂ Z y).2.hom.charZero
end GlobalTheory.SmallSecHeight
