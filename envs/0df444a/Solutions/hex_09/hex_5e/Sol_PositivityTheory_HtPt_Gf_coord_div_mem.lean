-- Prove2me | solution 1 for PositivityTheory.HtPt.Gf.coord_div_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:29:13.248984+00:00
-- url     : https://prove2.me/submissions/c4fc0162-b777-4f60-aaa4-deac02500f7c

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Theorems.hex_1c.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomog_iff_c75df70a60fa
import Theorems.hex_2a.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_Bridge_weight_blockWeight_3721b3973afe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open GroundTheory.Heights₂.Heights.NumbersDVR (blockWeight bundleIdx pairProjCoord projCoord segreVec)
open GroundTheory.Heights₂.Heights.Bridge (isMultiHomog_iff weight_blockWeight)
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gf
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
variable {o : Type} [CommRing o] [Algebra o Ω]
omit [∀ k, Fintype (J k)]
namespace PositivityTheory.HtPt.Gf
theorem _root_.solution {y : (Σ k, J k) → Ω} {t : ∀ k, J k} (ht : mseg y t ≠ 0) (k : K) (i : J k) :
    y ⟨k, i⟩ / y ⟨k, t k⟩ ∈ chartRing o (mseg y) t := by
  classical
  have h := div_mem_chartRing (o := o) (mseg y) t (Function.update t k i)
  convert h using 1
  unfold mseg
  rw [← Finset.prod_div_distrib, Finset.prod_eq_single k (fun j _ hj => ?_) (by simp)]
  · simp
  · rw [Function.update_of_ne hj, div_self (Finset.prod_ne_zero_iff.1 ht j (Finset.mem_univ j))]
end PositivityTheory.HtPt.Gf
