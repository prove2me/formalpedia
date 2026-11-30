-- Prove2me | solution 1 for GlobalTheory.VDiv.sigmaConj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:56.722893+00:00
-- url     : https://prove2.me/submissions/e28da8a9-1487-42f8-bdda-d0285c52e14a

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
noncomputable section
open CategoryTheory Module Matrix
open GlobalTheory GlobalTheory.VDiv
variable {R : Type} [CommRing R] {n : ℕ} [NeZero n]
namespace GlobalTheory.VDiv
theorem _root_.solution (σ : R ≃+* R) (g : GL (Fin n) R) {ϖ : R} {β : Matrix (Fin n) (Fin n) R}
    (hβ : β ∈ BsetInt n ϖ) : sigmaConj σ g β ∈ BsetInt n ϖ := by
  obtain ⟨k₁, k₂, rfl⟩ := hβ
  exact ⟨g * k₁, k₂ * sigmaGL σ g⁻¹, by simp only [sigmaConj, Units.val_mul, Matrix.mul_assoc]⟩
end GlobalTheory.VDiv
