-- Prove2me | solution 1 for GlobalTheory.CurvRemainder.proj_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:12:57.276825+00:00
-- url     : https://prove2.me/submissions/48c62efd-fe61-4592-9239-08c8aea1b8ad

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
import Theorems.hex_49.hex_cb.Thm_GlobalTheory_CurvRemainder_re_form_nonneg
import Theorems.hex_b8.hex_a6.Thm_GlobalTheory_CurvRemainder_proj_eq
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]
namespace GlobalTheory.CurvRemainder
theorem _root_.solution {P₀ P : Matrix n n ℂ} (h₀ : P₀.PosSemidef) (h₁ : P.PosSemidef) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {X p q : n → ℂ}
    (h : ∀ w, form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X w
      = ((1 - σ : ℝ) : ℂ) * form P₀ p w + (σ : ℂ) * form P q w) :
    0 ≤ (1 - σ) * (form P₀ p p).re + σ * (form P q q).re
        - (form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X X).re := by
  rw [proj_eq h₀.isHermitian h₁.isHermitian h X, sub_self]
  have e : (form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) 0 0).re = 0 := by simp [form]
  rw [e, sub_zero]
  exact add_nonneg (mul_nonneg (by linarith) (re_form_nonneg h₀ _))
    (mul_nonneg hσ0 (re_form_nonneg h₁ _))
end GlobalTheory.CurvRemainder
