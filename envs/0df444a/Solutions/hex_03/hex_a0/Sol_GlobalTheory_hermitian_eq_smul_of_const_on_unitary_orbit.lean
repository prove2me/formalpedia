-- Prove2me | solution 1 for GlobalTheory.hermitian_eq_smul_of_const_on_unitary_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:24:57.43171+00:00
-- url     : https://prove2.me/submissions/fcaf44f0-df33-4efc-bb9b-97c947c5e346

import Mathlib
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero
import Theorems.hex_5b.hex_16.Thm_GlobalTheory_form_eq_smul_of_const_on_orbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Topology Matrix
open scoped ENNReal
namespace GlobalTheory
section Abstract
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
end Abstract
private theorem matForm_apply {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (x y : Fin r → ℂ) :
    matForm M x y = ∑ k, ∑ l, x k * M k l * (starRingEnd ℂ) (y l) := by
  simp [matForm, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
private theorem matForm_single {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    matForm M (Pi.single i 1) (Pi.single j 1) = M i j := by
  simp [matForm_apply, Pi.single_apply, apply_ite]
private theorem matForm_symm {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.IsHermitian)
    (x y : Fin r → ℂ) : matForm M y x = (starRingEnd ℂ) (matForm M x y) := by
  simp only [matForm_apply, map_sum, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have : (starRingEnd ℂ) (M k l) = M l k := hM.apply l k
  rw [this]; ring
private theorem matForm_conj {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ)
    (u : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (i j : Fin r) :
    ((LinearMap.toMatrix' u)ᵀ * M * (LinearMap.toMatrix' u).map (starRingEnd ℂ)) i j
      = matForm M (u (Pi.single i 1)) (u (Pi.single j 1)) := by
  simp only [matForm_apply, Matrix.mul_apply, transpose_apply, map_apply,
    LinearMap.toMatrix'_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
end GlobalTheory
end

set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped ENNReal
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (r : ℕ) (A B : Matrix (Fin r) (Fin r) ℂ) (i : Fin r) (e : ℂ), e ≠ 0 → A.IsHermitian → B.IsHermitian → B.det ≠ 0 → (∀ u : Matrix (Fin r) (Fin r) ℂ, uᵀ * B * u.map (starRingEnd ℂ) = B → (uᵀ * A * u.map (starRingEnd ℂ)) i i = e) → ∃ t : ℝ, t ≠ 0 ∧ A = (t : ℂ) • B := by
  intro r A B i e he hA hB hdet h
  obtain ⟨t, ht, hAB⟩ := form_eq_smul_of_const_on_orbit (matForm A) (matForm B)
    (matForm_symm hA) (matForm_symm hB) (Pi.single i 1) e he
    (by
      by_contra hcon
      push_neg at hcon
      apply hdet
      refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
      rw [← matForm_single B i j, hcon])
    (fun u hu => by
      rw [← matForm_conj]
      apply h
      ext j k
      rw [matForm_conj, hu, matForm_single])
  refine ⟨t, ht, ?_⟩
  ext j k
  rw [← matForm_single A j k, hAB, matForm_single, Matrix.smul_apply, smul_eq_mul]
end GlobalTheory
