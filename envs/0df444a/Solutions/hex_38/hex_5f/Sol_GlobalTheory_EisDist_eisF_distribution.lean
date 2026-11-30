-- Prove2me | solution 1 for GlobalTheory.EisDist.eisF_distribution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:30:14.060585+00:00
-- url     : https://prove2.me/submissions/96231a0a-f86a-4dff-8ac7-e0b9541a017c

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
import Theorems.hex_98.hex_cd.Thm_GlobalTheory_EisDist_dist_pos
import Theorems.hex_6d.hex_81.Thm_GlobalTheory_EisDist_dist_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist
namespace GlobalTheory.EisDist
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (M j : ℕ) (K : Type) [Field K] [CharZero K] (ζ : K), IsPrimitiveRoot ζ (p * M) → 0 < M → 1 ≤ j → ∀ a₁ a₂ : ℤ, ¬ ((M : ℤ) ∣ a₁ ∧ (M : ℤ) ∣ a₂) → ∀ r : ℕ, ∑ i₁ ∈ Finset.range p, ∑ i₂ ∈ Finset.range p, eisF j (p * M) ζ (a₁ + M * i₁) (a₂ + M * i₂) r = (p : K) ^ ((2 : ℤ) - j) * vp p (eisF j M (ζ ^ p) a₁ a₂) r := by
  intro p hpf M j K _ _ ζ hζ hM hj a₁ a₂ hx r
  have hp : 0 < p := hpf.out.pos
  by_cases hr : r = 0
  · subst hr
    simp only [eisF, vp, dvd_zero, Nat.zero_div, ↓reduceIte]
    exact dist_const p M j hp ζ hζ hM a₁ a₂ hx
  · simp only [eisF, vp, if_neg hr]
    rw [dist_pos p M j hp ζ hζ hM hj a₁ a₂ r hr]
    by_cases hpr : p ∣ r
    · have hne : ¬ r / p = 0 := by
        intro h0
        obtain ⟨m, rfl⟩ := hpr
        rw [Nat.mul_div_cancel_left m hp] at h0
        subst h0
        simp at hr
      simp only [if_pos hpr, if_neg hne]
    · simp only [if_neg hpr]
end GlobalTheory.EisDist
