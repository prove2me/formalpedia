-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_chartMon_ratio_2deaba96b98d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:06:48.936278+00:00
-- url     : https://prove2.me/submissions/0eabfd73-57da-4f97-9035-81c52968118e

import Mathlib
import Definitions.hex_72.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsLocFrac
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
import Theorems.hex_6c.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_rs_prod_a3fd7fa4b3fa
import Theorems.hex_11.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_zpow_mem_of_rs_ne_zero_b64548e3a52d
import Theorems.hex_3e.hex_39.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_genPt_ne_zero_of_mseg_4e081d412e47
import Theorems.hex_95.hex_73.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_coord_ratio_7fe820c76b86

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
theorem _root_.solution (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {s s₀ : ∀ k, ι k}
    (hs : mseg (genPt (kap O) Q) s ≠ 0) (hs₀ : mseg (genPt (kap O) Q) s₀ ≠ 0) (m : K → ℤ) :
    chartMon x s m / chartMon x s₀ m ∈ locAlg x Q ∧
      rs x Q (chartMon x s m / chartMon x s₀ m) =
        chartMon (genPt (kap O) Q) s m / chartMon (genPt (kap O) Q) s₀ m := by
  have e : chartMon x s m / chartMon x s₀ m = ∏ k, (x ⟨k, s k⟩ / x ⟨k, s₀ k⟩) ^ m k := by
    rw [chartMon, chartMon, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ => (div_zpow _ _ _).symm
  have e' : chartMon (genPt (kap O) Q) s m / chartMon (genPt (kap O) Q) s₀ m =
      ∏ k, (genPt (kap O) Q ⟨k, s k⟩ / genPt (kap O) Q ⟨k, s₀ k⟩) ^ m k := by
    rw [chartMon, chartMon, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ => (div_zpow _ _ _).symm
  have hk : ∀ k, (x ⟨k, s k⟩ / x ⟨k, s₀ k⟩) ^ m k ∈ locAlg x Q ∧
      rs x Q ((x ⟨k, s k⟩ / x ⟨k, s₀ k⟩) ^ m k) =
        (genPt (kap O) Q ⟨k, s k⟩ / genPt (kap O) Q ⟨k, s₀ k⟩) ^ m k := by
    intro k
    obtain ⟨h1, h2⟩ := coord_ratio hPQ k (s k) (s₀ k) (genPt_ne_zero_of_mseg hs₀ k)
    have h0 : rs x Q (x ⟨k, s k⟩ / x ⟨k, s₀ k⟩) ≠ 0 := by
      rw [h2]
      exact div_ne_zero (genPt_ne_zero_of_mseg hs k) (genPt_ne_zero_of_mseg hs₀ k)
    obtain ⟨h3, h4⟩ := zpow_mem_of_rs_ne_zero hPQ h1 h0 (m k)
    exact ⟨h3, by rw [h4, h2]⟩
  rw [e, e']
  exact ⟨prod_mem fun k _ => (hk k).1, by
    rw [rs_prod hPQ _ _ fun k _ => (hk k).1]
    exact Finset.prod_congr rfl fun k _ => (hk k).2⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
