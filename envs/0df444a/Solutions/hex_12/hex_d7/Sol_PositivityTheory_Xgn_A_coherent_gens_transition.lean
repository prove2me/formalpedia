-- Prove2me | solution 1 for PositivityTheory.Xgn.A_coherent_gens.transition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:24:01.937885+00:00
-- url     : https://prove2.me/submissions/92e8ba25-df6c-4a70-b893-7b3cd9dfb7fa

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_bb.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwistedDualGensExist
import Definitions.hex_34.hex_01.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XCoherentGens
import Theorems.hex_54.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TwistedDualGensExist_ratio_mem_bfdbef1de55d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_coherent_gens
namespace PositivityTheory.Xgn.A_coherent_gens
theorem _root_.solution {o Ω : Type*} [CommRing o] [Field Ω] [Algebra o Ω] {K : Type} [Fintype K]
    [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) {c t : ∀ k, ι k}
    (ht : mseg x t ≠ 0) (a : K → ℤ) (m : ℕ) (hm : ∀ k, (m : ℤ) ≤ a k) :
    ∃ r ∈ chartRing o (mseg x) t,
      (chartMon x t a)⁻¹ * chartMon x c a = r * (mseg x c / mseg x t) ^ m := by
  refine ⟨∏ k, (x ⟨k, c k⟩ / x ⟨k, t k⟩) ^ (a k - m).toNat,
    prod_mem fun k _ => pow_mem (TwistedDualGensExist.ratio_mem (O := o) x ht k (c k)) _, ?_⟩
  simp only [chartMon, mseg]
  rw [← Finset.prod_div_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h : a k = (((a k - m).toNat + m : ℕ) : ℤ) := by
    have := hm k
    push_cast
    omega
  rw [← pow_add, ← zpow_natCast, ← h, div_zpow, div_eq_inv_mul]
end PositivityTheory.Xgn.A_coherent_gens
