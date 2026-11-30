-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.diam_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:58:22.001934+00:00
-- url     : https://prove2.me/submissions/ec0d6681-47f8-4592-8235-9be5d6e74a9d

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_7f.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_slMk
import Theorems.hex_2e.hex_2a.Thm_P2M_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_mul__335920cdf740
import Theorems.hex_68.hex_62.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_diam_conj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HeckeFamilyMatrices.CosetReps.mat_slMk

set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
theorem _root_.solution {N l : ℕ} (d : ZMod N) (σ : SL(2, ℤ)) (hσ : IsDiam N l d σ) :
    IsDCReps (Lev N l) (mat σ) (fun _ : Unit => mat σ) := by
  refine ⟨fun _ => ⟨1, 1, by simp⟩, fun γ₁ γ₂ => ⟨(), ⟨⟨(γ₁ : SL(2, ℤ)) * (σ * (γ₂ : SL(2, ℤ)) * σ⁻¹),
    mul_mem γ₁.2 (diam_conj hσ γ₂ γ₂.2)⟩, ?_⟩, fun _ _ => rfl⟩⟩
  simp only [← mat_mul']
  congr 1
  show (γ₁ : SL(2, ℤ)) * σ * γ₂ = (γ₁ : SL(2, ℤ)) * (σ * (γ₂ : SL(2, ℤ)) * σ⁻¹) * σ
  group
end GlobalTheory.HeckeFamilyMatrices.CosetReps
