-- Prove2me | solution 1 for GlobalTheory.TorusFourier.coeff_one_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:08:34.274293+00:00
-- url     : https://prove2.me/submissions/be4d286b-d7b6-4a90-935b-cb37c39609de

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_24.hex_c5.Thm_GlobalTheory_TorusFourier_eNeg_eq_one_iff
import Theorems.hex_49.hex_51.Thm_GlobalTheory_TorusFourier_exists_eNeg_ne_one
import Theorems.hex_65.hex_9b.Thm_GlobalTheory_TorusFourier_coeff_eq_zero_of_period

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
namespace GlobalTheory.TorusFourier
theorem _root_.solution {Γ : AddSubgroup W} [Countable Γ] {D : Set W}
    (hD : IsAddFundamentalDomain Γ D μ) {χ : W →ₗ[ℝ] ℝ} (hχ : ∀ l ∈ Γ, ∃ k : ℤ, χ l = k)
    (h0 : χ ≠ 0) : coeff μ D (fun _ => 1) χ = 0 := by
  obtain ⟨a, ha⟩ := exists_eNeg_ne_one h0
  exact coeff_eq_zero_of_period hD (fun _ _ _ => rfl) hχ (a := a) (fun _ => rfl)
    fun h => ha ((eNeg_eq_one_iff _ _).2 h)
end GlobalTheory.TorusFourier
