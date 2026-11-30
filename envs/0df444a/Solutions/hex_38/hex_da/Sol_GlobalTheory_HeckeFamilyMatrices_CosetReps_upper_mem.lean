-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.upper_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:31:19.824741+00:00
-- url     : https://prove2.me/submissions/92c0d4b8-57f2-4dce-93c7-f1ff6bba8219

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_7f.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_slMk
import Theorems.hex_4b.hex_00.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_slMk_mem_lev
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
theorem _root_.solution (N l p j : ℕ) :
    ∃ γ₁ γ₂ : Lev N l, !![1, (j : ℤ); 0, (p : ℤ)] = mat γ₁ * dg 1 p * mat γ₂ := by
  have h : (1 : ℤ) * 1 - (j : ℤ) * 0 = 1 := by ring
  refine ⟨1, ⟨slMk 1 j 0 1 h, slMk_mem_lev h (by simp) (by simp) (by simp) (by simp)⟩, ?_⟩
  show !![1, (j : ℤ); 0, (p : ℤ)] = (1 : Matrix (Fin 2) (Fin 2) ℤ) * dg 1 p * mat (slMk 1 j 0 1 h)
  rw [Matrix.one_mul, mat_slMk]
  ext i k
  fin_cases i <;> fin_cases k <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
end GlobalTheory.HeckeFamilyMatrices.CosetReps
