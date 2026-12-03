-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_chartLatQ_eq_852e4be6b0bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T00:05:30.548679+00:00
-- url     : https://prove2.me/submissions/7086d4db-d1c5-4bf0-8860-3846709949ca

import Mathlib
import Definitions.hex_fe.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsDimZero
import Definitions.hex_17.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbFnValueSpan
import Definitions.hex_b1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveAlgebraic
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
import Theorems.hex_14.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_zpow_mem_chart_003a4c975dc2
import Theorems.hex_5a.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_chart_le_9243357e54b3
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
theorem _root_.solution {y : (Σ k, ι k) → Ω} (hP : IsArithVar (mCoordIdeal y) 1) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (a : K → ℤ) (n : ℕ) :
    chartLatQ y a n = (Subalgebra.toSubmodule (chartRingQ y c)).map
      (LinearMap.mulRight ℚ (∏ k, y ⟨k, c k⟩ ^ ((n : ℤ) * a k))) := by
  have hu : ∀ c' : ∀ k, ι k, (∀ k, y ⟨k, c' k⟩ ≠ 0) →
      (∏ k, y ⟨k, c' k⟩ ^ (-((n : ℤ) * a k))) * ∏ k, y ⟨k, c' k⟩ ^ ((n : ℤ) * a k) = 1 := by
    intro c' hc'
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => by rw [← zpow_add₀ (hc' k), neg_add_cancel, zpow_zero]
  ext s
  constructor
  · intro hs
    refine Submodule.mem_map.mpr ⟨s * ∏ k, y ⟨k, c k⟩ ^ (-((n : ℤ) * a k)), hs c hc, ?_⟩
    rw [LinearMap.mulRight_apply, mul_assoc, hu c hc, mul_one]
  · rintro ⟨t, ht, rfl⟩ c' hc'
    rw [LinearMap.mulRight_apply]
    have e : (∏ k, y ⟨k, c k⟩ ^ ((n : ℤ) * a k)) * ∏ k, y ⟨k, c' k⟩ ^ (-((n : ℤ) * a k)) =
        ∏ k, (y ⟨k, c k⟩ / y ⟨k, c' k⟩) ^ ((n : ℤ) * a k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [div_zpow, zpow_neg, div_eq_mul_inv]
    rw [mul_assoc, e]
    exact mul_mem (chart_le hP c c' hc' ht) (prod_mem fun k _ => zpow_mem_chart hP c' hc' k (c k) _)
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
