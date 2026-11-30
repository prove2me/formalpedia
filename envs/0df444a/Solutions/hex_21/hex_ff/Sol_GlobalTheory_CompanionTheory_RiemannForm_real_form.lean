-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RiemannForm.real_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:49:46.997856+00:00
-- url     : https://prove2.me/submissions/4b97d6f6-5cf4-4d6d-9c06-a42b34e6b759

import Mathlib
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Definitions.hex_57.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLattice
import Theorems.hex_a4.hex_f4.Thm_GlobalTheory_CompanionTheory_RiemannForm_dot_mulVec_symm
import Theorems.hex_8b.hex_33.Thm_GlobalTheory_CompanionTheory_RiemannForm_exists_mulVec_eq_of_orthogonal_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RiemannForm
namespace GlobalTheory.CompanionTheory.RiemannForm
theorem _root_.solution {g : ℕ} (Br S Y : Matrix (Fin g) (Fin g) ℝ) (c : ℝ) (hc : 0 < c) (hS : Sᵀ = S)
    (hBr : Brᵀ = Br)
    (hpos : ∀ v, Br *ᵥ v = 0 → c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Y *ᵥ v)
    (hSY : ∀ n, Br *ᵥ n = 0 → S *ᵥ (Y *ᵥ n) = n)
    (hBS : ∀ y, Br *ᵥ (S *ᵥ y) = 0) (y : Fin g → ℝ) :
    0 ≤ y ⬝ᵥ S *ᵥ y ∧ c * (y ⬝ᵥ S *ᵥ y) ≤ y ⬝ᵥ y ∧
      (y ⬝ᵥ S *ᵥ y = 0 → ∃ w, Br *ᵥ w = y) := by
  have hn := hBS y
  have h2 : y ⬝ᵥ S *ᵥ y = (S *ᵥ y) ⬝ᵥ Y *ᵥ (S *ᵥ y) := by
    rw [← dot_mulVec_symm S hS, hSY _ hn]
  have h3 := hpos _ hn
  rw [← h2] at h3
  have hself : ∀ a : Fin g → ℝ, 0 ≤ a ⬝ᵥ a := fun a =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hnn := hself (S *ᵥ y)
  have h4 := hself (y - c • (S *ᵥ y))
  have h5 : (y - c • (S *ᵥ y)) ⬝ᵥ (y - c • (S *ᵥ y)) =
      y ⬝ᵥ y - 2 * c * (y ⬝ᵥ S *ᵥ y) + c ^ 2 * ((S *ᵥ y) ⬝ᵥ (S *ᵥ y)) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (S *ᵥ y) y]
    ring
  rw [h5] at h4
  refine ⟨le_trans (mul_nonneg hc.le hnn) h3, ?_, fun h0 => ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]
  · have hnz : S *ᵥ y = 0 := by
      have : (S *ᵥ y) ⬝ᵥ (S *ᵥ y) = 0 := by
        rw [h0] at h3
        nlinarith
      exact dotProduct_self_eq_zero.1 this
    refine exists_mulVec_eq_of_orthogonal_ker Br hBr y fun m hm => ?_
    rw [← hSY m hm, dot_mulVec_symm S hS, hnz, zero_dotProduct]
end GlobalTheory.CompanionTheory.RiemannForm
