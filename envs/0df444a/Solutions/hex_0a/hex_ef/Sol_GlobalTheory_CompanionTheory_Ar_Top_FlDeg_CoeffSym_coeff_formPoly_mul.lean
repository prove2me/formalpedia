-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym.coeff_formPoly_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:53:35.990308+00:00
-- url     : https://prove2.me/submissions/5fc7f232-b91e-4d1b-89cf-ed8006a313e6

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_5e.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SymmetricFormPolynomialCoeff
import Theorems.hex_97.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_CoeffSym_letterCount_apply
import Theorems.hex_32.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_CoeffSym_prod_X_eq_monomial
import Theorems.hex_32.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_CoeffSym_letterCount_comp
import Theorems.hex_23.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_CoeffSym_exists_perm_of_letterCount_eq
import Theorems.hex_7f.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_CoeffSym_card_letterCount_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym
open MvPolynomial Finset
variable {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym
theorem _root_.solution (σ : Type) [Fintype σ] [DecidableEq σ] (n : ℕ) (a : (Fin n → σ) → ℝ)
    (hsym : ∀ (π : Equiv.Perm (Fin n)) (w : Fin n → σ), a (w ∘ π) = a w) (w₀ : Fin n → σ) (m : σ →₀ ℕ)
    (hm : ∀ p, m p = (Finset.univ.filter fun r => w₀ r = p).card) :
    coeff m (PB.formPoly n a) * ∏ p, ((m p).factorial : ℝ) = (n.factorial : ℝ) * a w₀ := by
  obtain rfl : m = letterCount w₀ := Finsupp.ext fun p => by rw [hm, letterCount_apply]
  have hc : coeff (letterCount w₀) (PB.formPoly n a) =
      ((univ.filter fun w : Fin n → σ => letterCount w = letterCount w₀).card : ℝ) * a w₀ := by
    unfold PB.formPoly
    rw [coeff_sum, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [prod_X_eq_monomial, coeff_C_mul, coeff_monomial]
    by_cases h : letterCount w = letterCount w₀
    · obtain ⟨π, rfl⟩ := exists_perm_of_letterCount_eq w w₀ h
      simp [letterCount_comp, hsym]
    · simp [h]
  rw [hc, ← card_letterCount_mul w₀]
  push_cast
  ring
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym
