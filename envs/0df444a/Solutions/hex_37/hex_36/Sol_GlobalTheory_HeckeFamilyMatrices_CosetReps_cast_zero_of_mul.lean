-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.cast_zero_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:18:16.222602+00:00
-- url     : https://prove2.me/submissions/6f30f50d-92e8-4859-808b-b0daefacd909

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
theorem _root_.solution {N l : ℕ} {x : ℤ} (h : (x : ZMod (N * l)) = 0) :
    (x : ZMod N) = 0 ∧ (x : ZMod l) = 0 := by
  rw [CharP.intCast_eq_zero_iff (ZMod (N * l)) (N * l)] at h
  push_cast at h
  exact ⟨(CharP.intCast_eq_zero_iff (ZMod N) N x).2 (dvd_trans (dvd_mul_right _ _) h),
    (CharP.intCast_eq_zero_iff (ZMod l) l x).2 (dvd_trans (dvd_mul_left _ _) h)⟩
end GlobalTheory.HeckeFamilyMatrices.CosetReps
