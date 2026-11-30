-- Prove2me | solution 1 for PositivityTheory.HtPt.Gf.exists_pow_mul_trans_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:01.316369+00:00
-- url     : https://prove2.me/submissions/88bef592-801c-49af-937b-1f486982cc1c

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Theorems.hex_09.hex_5e.Thm_PositivityTheory_HtPt_Gf_coord_div_mem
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
theorem _root_.solution {y : (Σ k, J k) → Ω} {s t : ∀ k, J k} (hs : mseg y s ≠ 0) (ht : mseg y t ≠ 0)
    (a : K → ℤ) : ∃ n : ℕ, (mseg y s / mseg y t) ^ n * (chartMon y s a / chartMon y t a) ∈
      chartRing o (mseg y) t := by
  refine ⟨∑ k, (a k).natAbs, ?_⟩
  set n := ∑ k, (a k).natAbs with hn
  have e : (mseg y s / mseg y t) ^ n * (chartMon y s a / chartMon y t a) =
      ∏ k, (y ⟨k, s k⟩ / y ⟨k, t k⟩) ^ ((n : ℤ) + a k).toNat := by
    unfold mseg chartMon
    rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h1 : (a k).natAbs ≤ n := Finset.single_le_sum (f := fun k => (a k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
    have h2 : y ⟨k, s k⟩ / y ⟨k, t k⟩ ≠ 0 := div_ne_zero (Finset.prod_ne_zero_iff.1 hs k (Finset.mem_univ k))
      (Finset.prod_ne_zero_iff.1 ht k (Finset.mem_univ k))
    rw [← div_zpow, ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ h2]
  rw [e]
  exact prod_mem fun k _ => pow_mem (coord_div_mem ht k _) _
end PositivityTheory.HtPt.Gf
