-- Prove2me | solution 1 for BaseChangeColon.PlField.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:12:05.352781+00:00
-- url     : https://prove2.me/submissions/b887bce0-0849-404c-8787-23f3d7199718

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_4f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PEventualValueFacts
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLComapBaseExtension
import Theorems.hex_25.hex_43.Thm_BaseChangeColon_PlField_weight_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open BaseChangeColon BaseChangeColon.PlField
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
variable [∀ k, Fintype (ι k)]
namespace BaseChangeColon.PlField
theorem _root_.solution {n : ℕ} {d : (Σ k, ι k) →₀ ℕ}
    (h : ∀ k, n * Fintype.card (ι k) < Finsupp.weight (blockWeight ι) d k) :
    ∃ c : ∀ k, ι k, ∀ k, n ≤ d ⟨k, c k⟩ := by
  have : ∀ k, ∃ i : ι k, n ≤ d ⟨k, i⟩ := by
    intro k
    by_contra hc
    push Not at hc
    have h1 := h k
    rw [weight_eq_sum] at h1
    have h2 : ∑ i, d ⟨k, i⟩ ≤ ∑ _i : ι k, n := Finset.sum_le_sum fun i _ => (hc i).le
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h2
    omega
  choose c hc using this
  exact ⟨c, hc⟩
end BaseChangeColon.PlField
