-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.upper_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:19:58.325788+00:00
-- url     : https://prove2.me/submissions/d920a49e-88f0-4828-a632-d127c95403b2

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_7f.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_slMk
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
theorem _root_.solution {p i j : ℕ} (hi : i < p) (hj : j < p) (k : Matrix (Fin 2) (Fin 2) ℤ)
    (h : !![1, (i : ℤ); 0, (p : ℤ)] = k * !![1, (j : ℤ); 0, (p : ℤ)]) : i = j := by
  have e00 : (1 : ℤ) = k 0 0 := by
    have e := congrFun (congrFun h 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using e
  have e01 : (i : ℤ) = k 0 0 * j + k 0 1 * p := by
    have e := congrFun (congrFun h 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using e
  have hi' : (i : ℤ) < p := by exact_mod_cast hi
  have hj' : (j : ℤ) < p := by exact_mod_cast hj
  have hi0 : (0 : ℤ) ≤ i := by positivity
  have hj0 : (0 : ℤ) ≤ j := by positivity
  rw [← e00, one_mul] at e01
  have hk : k 0 1 = 0 := by
    rcases lt_trichotomy (k 0 1) 0 with hneg | hz | hpos
    · nlinarith [mul_le_mul_of_nonneg_right (show k 0 1 ≤ -1 by omega) (show (0 : ℤ) ≤ p by positivity)]
    · exact hz
    · nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ k 0 1 by omega) (show (0 : ℤ) ≤ p by positivity)]
  rw [hk, zero_mul, add_zero] at e01
  exact_mod_cast e01
end GlobalTheory.HeckeFamilyMatrices.CosetReps
