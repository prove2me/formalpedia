-- Prove2me | solution 1 for TransducerLCU.reuseGeometricDecay
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T19:42:46.354656+00:00
-- url     : https://prove2.me/submissions/82d18c53-4f2b-4c13-b0b7-5a14cdacdbc7

import Mathlib
import Definitions.hex_e8.hex_a0.Def_TransducerLCU_FiniteReuse

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem solution {κ : Type} [Fintype κ] [DecidableEq κ]
    (T : Matrix κ κ ℂ) (N : ℕ) (hN : 0 < N)
    (hT : ‖T‖ ≤ 1) (hInv : IsUnit (1 - T)) :
    reuseG T N = ((N : ℂ)⁻¹) • ((1 - T)⁻¹ * (1 - T ^ N)) ∧
    ‖reuseG T N‖ ≤ 2 * ‖(1 - T)⁻¹‖ / N ∧
    (4 * ‖(1 - T)⁻¹‖ ≤ N → ∀ q : ℕ, ‖(reuseG T N) ^ q‖ ≤ (1 / 2 : ℝ) ^ q) := by
  classical
  have hOne : ‖(1 : Matrix κ κ ℂ)‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix κ κ ℂ)
    simp only [Matrix.conjTranspose_one, one_mul] at h
    nlinarith [sq_nonneg (‖(1 : Matrix κ κ ℂ)‖ - 1)]
  have hinv : (1 - T)⁻¹ * (1 - T) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det (1 - T)).mp hInv)
  have heq : reuseG T N = ((N : ℂ)⁻¹) • ((1 - T)⁻¹ * (1 - T ^ N)) := by
    unfold reuseG
    rw [← mul_neg_geom_sum T N, ← Matrix.mul_assoc, hinv, one_mul]
  have hpow (k : ℕ) : ‖T ^ k‖ ≤ 1 := by
    induction k with
    | zero => simpa only [pow_zero]
    | succ k ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg T) hT)
  have hsub : ‖(1 : Matrix κ κ ℂ) - T ^ N‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by linarith [hpow N])
  have hbound : ‖reuseG T N‖ ≤ 2 * ‖(1 - T)⁻¹‖ / N := by
    rw [heq, norm_smul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (N : ℝ)⁻¹ * (‖(1 - T)⁻¹‖ * ‖(1 : Matrix κ κ ℂ) - T ^ N‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * (‖(1 - T)⁻¹‖ * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (norm_nonneg _))
          (by positivity)
      _ = _ := by ring
  refine ⟨heq, hbound, ?_⟩
  intro hScale q
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hHalf : ‖reuseG T N‖ ≤ 1 / 2 :=
    hbound.trans ((div_le_iff₀ hn).2 (by linarith))
  induction q with
  | zero => simpa only [pow_zero] using hOne
  | succ q ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul ih hHalf (norm_nonneg _) (by positivity))
