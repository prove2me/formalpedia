-- Prove2me | solution 1 for NatInvMeasMWU.claim_5_3_2_core_ergodic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:53:55.935302+00:00
-- url     : https://prove2.me/submissions/30d6cef2-7010-475f-91b6-066c8ab27b60

import Theorems.hex_cc.hex_8f.Thm_NatInvMeasMWU_claim_5_3_2_full_density
import Theorems.hex_b5.hex_ce.Thm_NatInvMeasMWU_claim_5_3_2_covering

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace CoreErgAux
open NatInvMeasMWU

theorem F_diff (a b : ℝ) : Differentiable ℝ (Fconj a b) := by
  intro y
  unfold Fconj
  have : (Real.exp (-a * y) + 1) ≠ 0 := by positivity
  fun_prop (disch := positivity)

theorem iter_inv (f : ℝ → ℝ) (B : Set ℝ) (h : f ⁻¹' B = B) : ∀ n : ℕ, f^[n] ⁻¹' B = B
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ, Set.preimage_comp, iter_inv f B h n, h]

end CoreErgAux

open CoreErgAux NatInvMeasMWU in
theorem solution (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∀ A : Set ℝ, MeasurableSet A → Fconj a b ⁻¹' A = A →
      volume (Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ A) = 0 ∨
        volume (Icc (Fconj a b (yr a)) (Fconj a b (yl a)) \ A) = 0 := by
  intro A hA hinv
  by_cases h0 : volume (Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ A) = 0
  · exact Or.inl h0
  right
  obtain ⟨u, v, hu, huv, hv, hnull⟩ :=
    claim_5_3_2_full_density a b ha₁ ha₂ hb₁ hb₂ h₂ h₃ A hA hinv h0
  obtain ⟨k, hk⟩ := claim_5_3_2_covering a b ha₁ ha₂ hb₁ hb₂ h₂ h₃ u v hu huv hv
  have hsub : Icc (Fconj a b (yr a)) (Fconj a b (yl a)) \ A ⊆
      (Fconj a b)^[k] '' (Icc u v \ A) := by
    rintro y ⟨hyK, hyA⟩
    obtain ⟨x, hx, rfl⟩ := hk hyK
    refine ⟨x, ⟨hx, fun hxA => hyA ?_⟩, rfl⟩
    have : x ∈ (Fconj a b)^[k] ⁻¹' A := by rw [iter_inv _ A hinv k]; exact hxA
    exact this
  have hd : DifferentiableOn ℝ (Fconj a b)^[k] (Icc u v \ A) :=
    ((F_diff a b).iterate k).differentiableOn
  exact measure_mono_null hsub
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hnull)
