-- Prove2me | solution 1 for P2M_GlobalTheory_LaurentFJ_coeff_eq_zero_of_mem_SSgt__e61e43d67a3b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:10:37.385327+00:00
-- url     : https://prove2.me/submissions/89ad8be9-eb10-4911-bff8-7227df67d419

import Mathlib
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_a1.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CoeffEqZeroOfHasSumZero
import Theorems.hex_6a.hex_27.Thm_GlobalTheory_LaurentFJ_coeff_mul_zpow_eq_mul_fj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LaurentFJ
open Complex ReciprocityTheory.ChartRestriction.G.FD
noncomputable section
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {r : ℕ}
namespace GlobalTheory.LaurentFJ
theorem _root_.solution (X : Data E r) {la : Wt X.Ψ r} {c : ℝ} {P : Frame X.Ψ r → ℂ}
    (hP : P ∈ X.SSgt la c) {ξ : Fin r → E} (hξ : X.IsIso ξ) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
    (sb : X.Ψ → ℝ) (hsb : ∀ τ, 0 ≤ sb τ) (ν₀ : X.Ψ → ℝ) (hν₀ : ∑ τ, ν₀ τ ≤ c) (j : ℤ)
    (hj : 2 * ∑ τ, ν₀ τ * sb τ = j)
    (huniq : ∀ ν : X.Ψ → ℝ, X.fj la ξ ν P x ≠ 0 → 2 * ∑ τ, ν τ * sb τ = j → ν = ν₀)
    (hint : ∀ ν : X.Ψ → ℝ, X.fj la ξ ν P x ≠ 0 → ∃ k : ℤ, 2 * ∑ τ, ν τ * sb τ = k)
    (κ u₁ : ℂ) (hu₁ : u₁ ≠ 0) (a : ℤ → ℂ) (T : ℝ)
    (ha : ∀ w : ℂ, T < w.im → HasSum (fun n : ℤ => a n * (u₁ * cexp (2 * Real.pi * I * w)) ^ n)
      (κ * P (X.flow ξ (fun τ => w * sb τ) x))) :
    a j = 0 := by
  have h := coeff_mul_zpow_eq_mul_fj X hP.1.1.1 hξ hx sb hsb ν₀ j hj huniq hint κ u₁ a T ha
  rw [hP.2 ξ hξ ν₀ hν₀ x hx, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (zpow_ne_zero _ hu₁)
end GlobalTheory.LaurentFJ
