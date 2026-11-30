-- Prove2me | solution 1 for GlobalTheory.TorusFourier.coeff_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:46:10.364142+00:00
-- url     : https://prove2.me/submissions/5c424fc3-f105-4034-89b4-3ea890eaa034

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_7d.hex_02.Thm_GlobalTheory_TorusFourier_eNeg_add
import Theorems.hex_24.hex_c5.Thm_GlobalTheory_TorusFourier_eNeg_eq_one_iff
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_TorusFourier_eNeg_neg_mul
import Theorems.hex_72.hex_db.Thm_GlobalTheory_TorusFourier_setIntegral_add_right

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
    (hD : IsAddFundamentalDomain Γ D μ) {f : W → ℂ}
    (hf : ∀ l ∈ Γ, ∀ x, f (x + l) = f x) {χ : W →ₗ[ℝ] ℝ} (hχ : ∀ l ∈ Γ, ∃ k : ℤ, χ l = k)
    (a : W) : coeff μ D (fun x => f (x + a)) χ = eNeg (-χ) a * coeff μ D f χ := by
  simp only [coeff, setAverage_eq]
  rw [mul_smul_comm, ← setIntegral_add_right hD (g := fun b => f b * eNeg χ b) ?_ a,
    ← integral_const_mul]
  · congr 2
    ext x
    rw [eNeg_add]
    linear_combination (-(f (x + a) * eNeg χ x)) * eNeg_neg_mul χ a
  · intro l hl x
    rw [hf l hl, eNeg_add, (eNeg_eq_one_iff _ _).2 (hχ l hl), mul_one]
end GlobalTheory.TorusFourier
