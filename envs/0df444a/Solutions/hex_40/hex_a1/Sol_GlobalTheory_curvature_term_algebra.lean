-- Prove2me | solution 1 for GlobalTheory.curvature_term_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:46:45.859393+00:00
-- url     : https://prove2.me/submissions/68aa437f-88b5-4f3e-911a-404d253ba130

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_0b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormConstantFormula
import Theorems.hex_23.hex_da.Thm_GlobalTheory_HermFrame_conj_form
import Theorems.hex_f3.hex_96.Thm_GlobalTheory_HermFrame_form_add
import Theorems.hex_a2.hex_07.Thm_GlobalTheory_HermFrame_form_add_left
import Theorems.hex_bf.hex_be.Thm_GlobalTheory_HermFrame_form_add_right
import Theorems.hex_63.hex_66.Thm_GlobalTheory_HermFrame_form_smul
import Theorems.hex_3f.hex_4a.Thm_GlobalTheory_HermFrame_form_sub_right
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
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {n : Type} [Fintype n] {P₀ P : Matrix n n ℂ} (σ : ℝ) {θ₀ θ θs : Matrix n n ℂ} {d ℓ Φ₀ Φ Φs D₀ D Ds : ℂ} {v : n → ℂ}, P₀.IsHermitian → P.IsHermitian → Φ₀ = form P₀ (θ₀ *ᵥ v) (θ₀ *ᵥ v) - D₀ → Φ = form P (θ *ᵥ v) (θ *ᵥ v) - D → Φs = form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) (θs *ᵥ v) (θs *ᵥ v) - Ds → Ds = ((1 - σ : ℝ) : ℂ) * D₀ + (σ : ℂ) * D + (form P v v - form P₀ v v) * ℓ + d * (form P v (θ *ᵥ v) - form P₀ v (θ₀ *ᵥ v)) + starRingEnd ℂ d * (form P (θ *ᵥ v) v - form P₀ (θ₀ *ᵥ v) v) → (∀ w, form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) ((θs - θ₀) *ᵥ v) w = (σ : ℂ) * form P ((θ - θ₀) *ᵥ v) w + d * (form P v w - form P₀ v w)) → Φs = ((1 - σ : ℝ) : ℂ) * Φ₀ + (σ : ℂ) * Φ + ((form P₀ v v - form P v v) * ℓ - 2 * ((d * starRingEnd ℂ (form P ((θ - θ₀) *ᵥ v) v)).re : ℂ) + form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) ((θs - θ₀) *ᵥ v) ((θs - θ₀) *ᵥ v) - (σ : ℂ) * form P ((θ - θ₀) *ᵥ v) ((θ - θ₀) *ᵥ v)) := by
  intro n _ P₀ P σ θ₀ θ θs d ℓ Φ₀ Φ Φs D₀ D Ds v hP₀ hP hΦ₀ hΦ hΦs hDs hX
  subst hΦ₀ hΦ hΦs hDs
  have eθs : θs *ᵥ v = θ₀ *ᵥ v + (θs - θ₀) *ᵥ v := by rw [sub_mulVec]; abel
  have eθ : θ *ᵥ v = θ₀ *ᵥ v + (θ - θ₀) *ᵥ v := by rw [sub_mulVec]; abel
  have h1 := hX (θ₀ *ᵥ v)
  have h2 : form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) (θ₀ *ᵥ v) ((θs - θ₀) *ᵥ v) =
      starRingEnd ℂ (form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) ((θs - θ₀) *ᵥ v) (θ₀ *ᵥ v)) := by
    simp only [form_add, form_smul, map_add, map_mul, Complex.conj_ofReal, conj_form hP₀, conj_form hP]
  rw [eθs, eθ]
  generalize θ₀ *ᵥ v = a at *
  generalize (θs - θ₀) *ᵥ v = X at *
  generalize (θ - θ₀) *ᵥ v = Y at *
  simp only [form_add_left, form_add_right]
  have h3 : ∀ z : ℂ, (2 : ℂ) * (z.re : ℂ) = z + starRingEnd ℂ z := fun z => by
    rw [Complex.add_conj]; push_cast; ring
  rw [h2, h1, h3]
  simp only [form_add, form_smul, map_add, map_sub, map_mul, Complex.conj_ofReal, conj_form hP₀,
    conj_form hP, Complex.conj_conj, form_sub_right]
  ring
end GlobalTheory
