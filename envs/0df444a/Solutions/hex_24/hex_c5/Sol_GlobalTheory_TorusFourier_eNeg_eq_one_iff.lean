-- Prove2me | solution 1 for GlobalTheory.TorusFourier.eNeg_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:16:28.605935+00:00
-- url     : https://prove2.me/submissions/0bc202cf-46cc-432a-89a3-40547dfbf54d

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain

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
variable {W W₁ : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W₁] [Module ℝ W₁]
namespace GlobalTheory.TorusFourier
theorem _root_.solution (χ : W →ₗ[ℝ] ℝ) (a : W) : eNeg χ a = 1 ↔ ∃ k : ℤ, χ a = k := by
  rw [eNeg, Complex.exp_eq_one_iff]
  have h : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have : (χ a : ℂ) = ((-n : ℤ) : ℝ) := by
      apply mul_left_cancel₀ h
      push_cast
      linear_combination -hn
    exact_mod_cast this
  · rintro ⟨k, hk⟩
    exact ⟨-k, by rw [hk]; push_cast; ring⟩
end GlobalTheory.TorusFourier
