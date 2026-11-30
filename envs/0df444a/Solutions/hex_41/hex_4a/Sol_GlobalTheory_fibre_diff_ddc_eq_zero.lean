-- Prove2me | solution 1 for GlobalTheory.fibre_diff_ddc_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:23:45.898703+00:00
-- url     : https://prove2.me/submissions/7fa07f38-c215-4924-974e-07986f037b13

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqualDifferencePluriharmonic
import Theorems.hex_29.hex_59.Thm_GlobalTheory_fibre_secondDeriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (B : Set E), IsOpen B → ∀ b ∈ B, ∀ F₁ F₂ : Pt E g → ℝ, ContDiffOn ℝ ∞ F₁ (cov B g) → ContDiffOn ℝ ∞ F₂ (cov B g) → (∀ P ∈ cov B g, ∀ v w : Pt E g, ddc F₁ P v w = ddc F₂ P v w) → ContDiff ℝ ∞ (fun z : Fin g → ℂ => F₁ (b, z) - F₂ (b, z)) ∧ ∀ z a w : Fin g → ℂ, fderiv ℝ (fun y => fderiv ℝ (fun z : Fin g → ℂ => F₁ (b, z) - F₂ (b, z)) y (Complex.I • a)) z w = fderiv ℝ (fun y => fderiv ℝ (fun z : Fin g → ℂ => F₁ (b, z) - F₂ (b, z)) y (Complex.I • w)) z a := by
  intro g E _ _ B hB b hb F₁ F₂ h1 h2 hddc
  have hopen : IsOpen (cov B g) := hB.prod isOpen_univ
  have hres : ∀ F : Pt E g → ℝ, ContDiffOn ℝ ∞ F (cov B g) →
      ContDiff ℝ ∞ (fun z : Fin g → ℂ => F (b, z)) := fun F hF =>
    contDiff_iff_contDiffAt.2 fun z =>
      (hF.contDiffAt (hopen.mem_nhds ⟨hb, Set.mem_univ _⟩)).comp z
        (contDiff_const.prodMk contDiff_id).contDiffAt
  have s1 := hres F₁ h1
  have s2 := hres F₂ h2
  refine ⟨s1.sub s2, fun z a w => ?_⟩
  have hd : ∀ y, fderiv ℝ (fun z : Fin g → ℂ => F₁ (b, z) - F₂ (b, z)) y =
      fderiv ℝ (fun z : Fin g → ℂ => F₁ (b, z)) y - fderiv ℝ (fun z : Fin g → ℂ => F₂ (b, z)) y :=
    fun y => fderiv_sub ((s1.differentiable (by simp)) y) ((s2.differentiable (by simp)) y)
  have hsplit : ∀ c : Fin g → ℂ,
      (fun y => fderiv ℝ (fun z : Fin g → ℂ => F₁ (b, z) - F₂ (b, z)) y c) =
      fun y => fderiv ℝ (fun z : Fin g → ℂ => F₁ (b, z)) y c -
        fderiv ℝ (fun z : Fin g → ℂ => F₂ (b, z)) y c := fun c => by
    funext y; rw [hd y]; rfl
  have hsec : ∀ c d : Fin g → ℂ,
      fderiv ℝ (fun y => fderiv ℝ (fun z : Fin g → ℂ => F₁ (b, z) - F₂ (b, z)) y c) z d =
      fderiv ℝ (fun Q => fderiv ℝ F₁ Q (0, c)) (b, z) (0, d) -
        fderiv ℝ (fun Q => fderiv ℝ F₂ Q (0, c)) (b, z) (0, d) := fun c d => by
    obtain ⟨d1, e1⟩ := fibre_secondDeriv B hB b hb F₁ h1 c z
    obtain ⟨d2, e2⟩ := fibre_secondDeriv B hB b hb F₂ h2 c z
    rw [hsplit c, fderiv_fun_sub d1 d2, ContinuousLinearMap.sub_apply, e1, e2]
  have h := hddc (b, z) ⟨hb, Set.mem_univ _⟩ (0, a) (0, w)
  simp only [ddc, Prod.smul_mk, smul_zero] at h
  have hpi : (1 / (4 * π) : ℝ) ≠ 0 := by positivity
  have h' := mul_left_cancel₀ hpi h
  rw [hsec, hsec]
  linarith
end GlobalTheory
