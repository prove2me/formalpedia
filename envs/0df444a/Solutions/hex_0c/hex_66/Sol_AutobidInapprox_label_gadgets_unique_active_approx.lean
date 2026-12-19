-- Prove2me | solution 1 for AutobidInapprox.label_gadgets_unique_active_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:05:58.419921+00:00
-- url     : https://prove2.me/submissions/40412990-1a63-4a4c-82f2-be70e8001862

import Mathlib
import Theorems.hex_c6.hex_1d.Thm_AutobidInapprox_lemma_3_6_approx
import Theorems.hex_fe.hex_de.Thm_AutobidInapprox_label_gadgets_restrict_approx

noncomputable section
open Classical

open AutobidInapprox in
theorem solution (d : ℕ) {L : Type} [Fintype L] (η M K β θ : ℝ)
    (hη : 0 < η) (hM : 1 ≤ M) (hK : 0 < K) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hL : 2 ≤ Fintype.card L)
    (hθ1 : M * Fintype.card L + K < (1 - β) ^ 2 * (Fintype.card L + K) * θ)
    (hθ2 : M * Fintype.card L + K < (1 - β) * K * θ)
    (m : Fin d × L → ℝ) (x : Fin d × L → Fin d × Option L → ℝ)
    (h : (labelGadgets d L η M K).IsApproxEquilibrium β m x) (k : Fin d) (σ₁ σ₂ : L)
    (h₁ : θ ≤ m (k, σ₁)) (h₂ : θ ≤ m (k, σ₂)) : σ₁ = σ₂ := by
  by_contra hne
  have hr := label_gadgets_restrict_approx d η M K β hη hM hK hβ m x h k
  have h1β : 0 ≤ 1 - β := by linarith
  rcases (lemma_3_6_approx η M K β hη hM hK hβ0 hβ hL).2 _ _ hr with hsmall | ⟨_, hsec⟩
  · have hc : 0 ≤ (1 - β) ^ 2 * (Fintype.card L + K) := by positivity
    have := mul_le_mul_of_nonneg_left h₁ hc
    have := hsmall σ₁
    linarith
  · have hsh : min (m (k, σ₁)) (m (k, σ₂)) ≤ secondHighest (fun σ => m (k, σ)) := by
      unfold secondHighest
      exact (Finset.le_fold_max _).2 (Or.inr ⟨(σ₁, σ₂), by simp [Finset.mem_offDiag, hne], le_rfl⟩)
    have hθ : θ ≤ secondHighest (fun σ => m (k, σ)) := le_trans (le_min h₁ h₂) hsh
    have hc : 0 ≤ (1 - β) * K := mul_nonneg h1β hK.le
    have := mul_le_mul_of_nonneg_left hθ hc
    linarith
