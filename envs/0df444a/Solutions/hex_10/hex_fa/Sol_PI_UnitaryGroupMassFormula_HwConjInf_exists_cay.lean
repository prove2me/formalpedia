-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.exists_cay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:23:00.649417+00:00
-- url     : https://prove2.me/submissions/cb22d81d-1f0c-468f-bc15-0daf97b4f903

import Definitions.hex_60.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensStepOf
import Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix
open scoped ComplexOrder
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {n : ℕ}
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Yᴴ * Y = 1) (h1 : (1 + Y).det ≠ 0) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ, Xᴴ = -X ∧ cay X = Y := by
  have hA : IsUnit (1 + Y).det := isUnit_iff_ne_zero.mpr h1
  have hYY : Y * Yᴴ = 1 := by
    first
      | exact mul_eq_one_comm.1 hY
      | exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hY
  have hc : Commute (1 + Y) (Y - 1) :=
    ((Commute.one_left Y).add_left (Commute.refl Y)).sub_right (Commute.one_right _)
  have hcinv : (1 + Y)⁻¹ * (Y - 1) = (Y - 1) * (1 + Y)⁻¹ := by
    calc (1 + Y)⁻¹ * (Y - 1) = (1 + Y)⁻¹ * (Y - 1) * ((1 + Y) * (1 + Y)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
      _ = (1 + Y)⁻¹ * ((1 + Y) * (Y - 1)) * (1 + Y)⁻¹ := by
          rw [hc.eq]
          simp only [Matrix.mul_assoc]
      _ = (Y - 1) * (1 + Y)⁻¹ := by
          rw [← Matrix.mul_assoc (1 + Y)⁻¹, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
  refine ⟨(1 - Y) * (1 + Y)⁻¹, ?_, ?_⟩
  · have hinv : ((1 + Y)ᴴ)⁻¹ = (1 + Y)⁻¹ * Y := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, ← Matrix.mul_assoc]
      have e : 1 + Yᴴ = Yᴴ * (1 + Y) := by
        rw [Matrix.mul_add, Matrix.mul_one, hY, add_comm]
      rw [e, Matrix.mul_assoc Yᴴ, Matrix.mul_nonsing_inv _ hA, Matrix.mul_one, hY]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hinv, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hYY, hcinv,
      ← neg_mul, neg_sub]
  · have hsum : 1 + (1 - Y) * (1 + Y)⁻¹ = (2 : ℂ) • (1 + Y)⁻¹ := by
      calc 1 + (1 - Y) * (1 + Y)⁻¹ = (1 + Y) * (1 + Y)⁻¹ + (1 - Y) * (1 + Y)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hA]
        _ = ((1 + Y) + (1 - Y)) * (1 + Y)⁻¹ := (Matrix.add_mul _ _ _).symm
        _ = (2 : ℂ) • (1 + Y)⁻¹ := by
            rw [show (1 + Y) + (1 - Y) = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) by
              rw [two_smul]; abel, Matrix.smul_mul, Matrix.one_mul]
    have hdiff : 1 - (1 - Y) * (1 + Y)⁻¹ = (2 : ℂ) • (Y * (1 + Y)⁻¹) := by
      calc 1 - (1 - Y) * (1 + Y)⁻¹ = (1 + Y) * (1 + Y)⁻¹ - (1 - Y) * (1 + Y)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hA]
        _ = ((1 + Y) - (1 - Y)) * (1 + Y)⁻¹ := (Matrix.sub_mul _ _ _).symm
        _ = (2 : ℂ) • (Y * (1 + Y)⁻¹) := by
            rw [show (1 + Y) - (1 - Y) = (2 : ℂ) • Y by rw [two_smul]; abel, Matrix.smul_mul]
    have hinv2 : ((2 : ℂ) • (1 + Y)⁻¹)⁻¹ = (2 : ℂ)⁻¹ • (1 + Y) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hA,
        mul_inv_cancel₀ two_ne_zero, one_smul]
    unfold cay
    rw [hsum, hdiff, hinv2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero,
      one_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.mul_one]
end PI.UnitaryGroupMassFormula.HwConjInf
