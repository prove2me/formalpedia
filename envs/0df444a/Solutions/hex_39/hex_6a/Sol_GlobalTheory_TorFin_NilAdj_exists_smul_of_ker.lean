-- Prove2me | solution 1 for GlobalTheory.TorFin.NilAdj.exists_smul_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:36:42.03176+00:00
-- url     : https://prove2.me/submissions/e487cce6-1fa2-4ace-92ce-4472aa8970c2

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_a9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.NilAdj
theorem solution {n : ℕ} (ψ φ : Fin n → ℂ) (h : ∀ w, φ ⬝ᵥ w = 0 → ψ ⬝ᵥ w = 0) :
    ∃ b : ℂ, ψ = b • φ := by
  classical
  by_cases hφ : φ = 0
  · refine ⟨0, ?_⟩
    funext i
    have := h (Pi.single i 1) (by simp [hφ])
    simpa using this
  · obtain ⟨i, hi⟩ : ∃ i, φ i ≠ 0 := by
      by_contra hc; push_neg at hc; exact hφ (funext hc)
    refine ⟨ψ ⬝ᵥ Pi.single i (φ i)⁻¹, ?_⟩
    funext j
    have hw := h (Pi.single j 1 - φ j • Pi.single i (φ i)⁻¹) (by
      simp [dotProduct_sub, dotProduct_smul, hi])
    simp [dotProduct_sub, dotProduct_smul] at hw
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct_single] at hw ⊢
    linear_combination hw
