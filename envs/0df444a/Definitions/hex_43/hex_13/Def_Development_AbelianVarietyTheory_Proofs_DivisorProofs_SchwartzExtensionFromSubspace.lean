-- Prove2me | Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzExtensionFromSubspace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzExtensionFromSubspace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:52:27.752806+00:00
-- url     : https://prove2.me/theorems/4313d975-88c0-5c04-a0eb-c2ff191a3255
-- title:
--   Schwartz Extension From Subspace
-- statement:
--   Definitions and structural lemmas for Schwartz Extension From Subspace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzExtensionFromSubspace.lean

import Mathlib
import Definitions.hex_04.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivSchwartzCompClmLe
import Theorems.hex_d4.hex_a7.Thm_GlobalTheory_SchwartzDerivativeCompositionBound_norm_iteratedFDeriv_schwartz_comp_clm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
noncomputable section
namespace GlobalTheory.SchwartzExtend
theorem norm_iteratedFDeriv_comp_clm_le {Y F : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Y →L[ℝ] F) (f : 𝓢(F, ℂ)) (i : ℕ) (y : Y) :
    ‖iteratedFDeriv ℝ i (fun z => f (L z)) y‖ ≤ ‖iteratedFDeriv ℝ i f (L y)‖ * ‖L‖ ^ i := by
  first
  | exact @_root_.GlobalTheory.SchwartzDerivativeCompositionBound.norm_iteratedFDeriv_schwartz_comp_clm_le
  | exact _root_.GlobalTheory.SchwartzDerivativeCompositionBound.norm_iteratedFDeriv_schwartz_comp_clm_le
  | (apply _root_.GlobalTheory.SchwartzDerivativeCompositionBound.norm_iteratedFDeriv_schwartz_comp_clm_le <;> assumption)
  | (intros; apply _root_.GlobalTheory.SchwartzDerivativeCompositionBound.norm_iteratedFDeriv_schwartz_comp_clm_le <;> assumption)
  | (intros; apply @_root_.GlobalTheory.SchwartzDerivativeCompositionBound.norm_iteratedFDeriv_schwartz_comp_clm_le <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.SchwartzDerivativeCompositionBound.norm_iteratedFDeriv_schwartz_comp_clm_le ..)
theorem pow_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have hm : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h1 : (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (by positivity) hm k
  rw [mul_pow] at h1
  refine h1.trans ?_
  gcongr
  have p1 := pow_nonneg ha k
  have p2 := pow_nonneg hb k
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith
def extCLM {Y F₁ F₂ : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (L₁ : Y →L[ℝ] F₁) (L₂ : Y →L[ℝ] F₂) (hL : ∀ y, ‖y‖ ≤ ‖L₁ y‖ + ‖L₂ y‖) (χ : 𝓢(F₂, ℂ)) :
    𝓢(F₁, ℂ) →L[ℂ] 𝓢(Y, ℂ) :=
  SchwartzMap.mkCLM (σ := RingHom.id ℂ) (fun φ y => φ (L₁ y) * χ (L₂ y))
    (fun φ ψ y => by simp [add_mul])
    (fun a φ y => by simp [smul_eq_mul, mul_assoc])
    (fun φ => ((φ.smooth ⊤).comp L₁.contDiff).mul ((χ.smooth ⊤).comp L₂.contDiff))
    (by
      rintro ⟨k, m⟩
      refine ⟨Finset.range (k + 1) ×ˢ Finset.range (m + 1),
        2 ^ k * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖L₁‖ ^ i * ‖L₂‖ ^ (m - i) *
          (SchwartzMap.seminorm ℂ 0 (m - i) χ + SchwartzMap.seminorm ℂ k (m - i) χ), by positivity,
        fun φ y => ?_⟩
      set S := (Finset.range (k + 1) ×ˢ Finset.range (m + 1)).sup (schwartzSeminormFamily ℂ F₁ ℂ) φ
      have hS : ∀ j ≤ k, ∀ i ≤ m, SchwartzMap.seminorm ℂ j i φ ≤ S := fun j hj i hi => by
        have := Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ F₁ ℂ) (x := φ)
          (s := Finset.range (k + 1) ×ˢ Finset.range (m + 1)) (i := (j, i))
          (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)
        simpa [SchwartzMap.schwartzSeminormFamily_apply] using this
      have hs₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Y => φ (L₁ z)) := (φ.smooth ⊤).comp L₁.contDiff
      have hs₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Y => χ (L₂ z)) := (χ.smooth ⊤).comp L₂.contDiff
      have hLe := norm_iteratedFDeriv_mul_le hs₁ hs₂ y (n := m) (by exact_mod_cast le_top)
      have hy : ‖y‖ ^ k ≤ 2 ^ k * (‖L₁ y‖ ^ k + ‖L₂ y‖ ^ k) :=
        (pow_le_pow_left₀ (norm_nonneg _) (hL y) k).trans (pow_add_le _ _ (norm_nonneg _) (norm_nonneg _) k)
      show ‖y‖ ^ k * ‖iteratedFDeriv ℝ m (fun z => φ (L₁ z) * χ (L₂ z)) y‖ ≤ _
      calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ m (fun z => φ (L₁ z) * χ (L₂ z)) y‖
          ≤ (2 ^ k * (‖L₁ y‖ ^ k + ‖L₂ y‖ ^ k)) * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
              (‖iteratedFDeriv ℝ i φ (L₁ y)‖ * ‖L₁‖ ^ i) *
              (‖iteratedFDeriv ℝ (m - i) χ (L₂ y)‖ * ‖L₂‖ ^ (m - i)) := by
            refine mul_le_mul hy (hLe.trans ?_) (norm_nonneg _) (by positivity)
            refine Finset.sum_le_sum fun i _ => ?_
            gcongr
            · exact norm_iteratedFDeriv_comp_clm_le L₁ φ i y
            · exact norm_iteratedFDeriv_comp_clm_le L₂ χ (m - i) y
        _ = 2 ^ k * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖L₁‖ ^ i * ‖L₂‖ ^ (m - i) *
              ((‖L₁ y‖ ^ k * ‖iteratedFDeriv ℝ i φ (L₁ y)‖) * ‖iteratedFDeriv ℝ (m - i) χ (L₂ y)‖ +
               ‖iteratedFDeriv ℝ i φ (L₁ y)‖ * (‖L₂ y‖ ^ k * ‖iteratedFDeriv ℝ (m - i) χ (L₂ y)‖)) := by
            rw [mul_assoc, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 2 ^ k * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖L₁‖ ^ i * ‖L₂‖ ^ (m - i) *
              (S * SchwartzMap.seminorm ℂ 0 (m - i) χ + S * SchwartzMap.seminorm ℂ k (m - i) χ) := by
            gcongr with i hi
            · exact (SchwartzMap.le_seminorm ℂ k i φ _).trans (hS k le_rfl i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
            · exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ χ _ _
            · exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ φ _ _).trans (hS 0 (Nat.zero_le _) i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
            · exact SchwartzMap.le_seminorm ℂ k (m - i) χ _
        _ = _ := by
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            exact Finset.sum_congr rfl fun i _ => by ring)
end GlobalTheory.SchwartzExtend


