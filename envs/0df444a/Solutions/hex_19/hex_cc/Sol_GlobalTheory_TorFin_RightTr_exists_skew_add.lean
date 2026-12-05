-- Prove2me | solution 1 for GlobalTheory.TorFin.RightTr.exists_skew_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:30.573203+00:00
-- url     : https://prove2.me/submissions/68a78a08-1e49-492b-a92f-1655fbf552b9

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLie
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
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.RightTr
variable {n : ℕ} {G : Type} [Group G] {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}
theorem solution (hH : Jᴴ = J) (hJ : IsUnit J.det) (Y : Matrix (Fin n) (Fin n) ℂ) :
    ∃ A B, IsSkew J A ∧ IsSkew J B ∧ Y = A + Complex.I • B := by
  have e1 : (J⁻¹ * Yᴴ * J)ᴴ * J = J * Y := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hH,
      ← mul_assoc, nonsing_inv_mul_cancel_right _ _ hJ]
  have e2 : J * (J⁻¹ * Yᴴ * J) = Yᴴ * J := by
    rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ hJ]
  generalize J⁻¹ * Yᴴ * J = Y' at e1 e2
  refine ⟨(1 / 2 : ℂ) • (Y - Y'), (-Complex.I / 2) • (Y + Y'), ?_, ?_, ?_⟩
  · unfold IsSkew
    have : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [conjTranspose_smul, this, conjTranspose_sub, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, e1, e2]
    module
  · unfold IsSkew
    have : star (-Complex.I / 2 : ℂ) = -(-Complex.I / 2) := by simp; ring
    rw [conjTranspose_smul, this, conjTranspose_add, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, e1, e2]
    module
  · have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
    rw [smul_smul, this]
    module
