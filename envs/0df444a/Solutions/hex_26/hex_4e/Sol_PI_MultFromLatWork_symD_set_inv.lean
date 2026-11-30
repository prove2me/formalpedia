-- Prove2me | solution 1 for PI.MultFromLatWork.symD_set_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:55.805912+00:00
-- url     : https://prove2.me/submissions/6bd82751-d391-4ce9-b5be-a6b56d104ae2

import Mathlib
import Definitions.hex_39.hex_07.Def_Formalism_PeriodIntegrals_LatCountG
import Definitions.hex_4d.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeMultiplicity_EncardLeOfFinset
import Theorems.hex_b5.hex_69.Thm_PI_MultFromLatWork_kset_unitary
import Theorems.hex_c6.hex_5c.Thm_PI_MultFromLatWork_kset_conjTranspose
import Theorems.hex_ba.hex_bf.Thm_PI_MultFromLatWork_inP_conj
import Theorems.hex_c1.hex_0e.Thm_PI_MultFromLatWork_hs_conj
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open Matrix
open scoped ENNReal
noncomputable section
open PI PI.MultFromLatWork
open Formalism.REAL
namespace PI.MultFromLatWork
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (g : UJ ε) :
    {t | ∃ k X : Matrix (Fin n) (Fin n) ℂ, k ∈ Kset ε ∧ inP ε X ∧
      ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = k * NormedSpace.exp X ∧
      t = Real.sqrt (hs X)} ⊆
    {t | ∃ k X : Matrix (Fin n) (Fin n) ℂ, k ∈ Kset ε ∧ inP ε X ∧
      (((g⁻¹ : UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) =
        k * NormedSpace.exp X ∧ t = Real.sqrt (hs X)} := by
  rintro t ⟨k, X, hk, hX, hg, rfl⟩
  obtain ⟨h1, h2⟩ := kset_unitary hk
  have hku : IsUnit k := ⟨⟨k, kᴴ, h2, h1⟩, rfl⟩
  have hkinv : k⁻¹ = kᴴ := Matrix.inv_eq_left_inv h1
  have hG : Xᴴ * Jm ε + Jm ε * X = 0 := hX.1
  have hX2 : X * Jm ε = -(Jm ε * X) := hX.2
  have hnX : inP ε (-X) := by
    refine ⟨?_, ?_⟩
    · show (-X)ᴴ * Jm ε + Jm ε * (-X) = 0
      rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, hG, neg_zero]
    · show -X * Jm ε = -(Jm ε * -X)
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hX2, neg_neg]
  refine ⟨kᴴ, k * -X * kᴴ, kset_conjTranspose hk, inP_conj hk hnX, ?_, ?_⟩
  · have hexp : NormedSpace.exp (k * -X * kᴴ) = k * NormedSpace.exp (-X) * kᴴ := by
      rw [← hkinv]
      exact Matrix.exp_conj k (-X) hku
    have hEE : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
      rw [← Matrix.exp_add_of_commute X (-X) (Commute.neg_right (Commute.refl X)), add_neg_cancel,
        NormedSpace.exp_zero]
    show (((g : (Matrix (Fin n) (Fin n) ℂ)ˣ)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
      Matrix (Fin n) (Fin n) ℂ) = _
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hg, hexp]
    calc k * NormedSpace.exp X * (kᴴ * (k * NormedSpace.exp (-X) * kᴴ)) =
        k * (NormedSpace.exp X * ((kᴴ * k) * NormedSpace.exp (-X))) * kᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.one_mul, hEE, Matrix.mul_one, h2]
  · rw [hs_conj h1]
    congr 1
    simp [hs, norm_neg]
end PI.MultFromLatWork
