-- Prove2me | solution 1 for MindUploadLiterature.Covariance.fiber_parameterization
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:12:09.297176+00:00
-- url     : https://prove2.me/submissions/a34bd0ef-4772-4259-873b-3c2e76d2ac60

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Definitions.hex_d9.hex_78.Def_MLF_Covariance
open scoped BigOperators

open MindUploadLiterature.Covariance
theorem solution (n : ℕ) (A S Q R : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.transpose = S) (hQ : Q.transpose = Q)
    (hSR : S * R = 1) (hRS : R * S = 1) :
    Balance A S Q ↔ ∃ K : Matrix (Fin n) (Fin n) ℝ,
      K.transpose = -K ∧ A = ((-(1 / 2 : ℝ)) • Q + K) * R := by
  let B := (-(1 / 2 : ℝ)) • Q
  have hBT : B.transpose = B := by simp only [B, Matrix.transpose_smul, hQ]
  have hBB : B + B = -Q := by
    unfold B
    rw [← add_smul, show (-(1/2 : ℝ)) + (-(1/2 : ℝ)) = -1 by norm_num, neg_one_smul]
  have hsk : Balance A S Q ↔ (A * S - B).transpose = -(A * S - B) := by
    unfold Balance
    rw [Matrix.transpose_sub, Matrix.transpose_mul, hS, hBT, eq_neg_iff_add_eq_zero]
    have h : S * A.transpose - B + (A * S - B) =
        A * S + S * A.transpose - (B + B) := by abel
    rw [h, hBB, sub_neg_eq_add]
  rw [hsk]
  constructor
  · intro h
    refine ⟨A * S - B, h, ?_⟩
    change A = (B + (A * S - B)) * R
    rw [add_comm B, sub_add_cancel, Matrix.mul_assoc, hSR, Matrix.mul_one]
  · rintro ⟨K, hK, hA⟩
    have hs : A * S - B = K := by
      rw [hA, Matrix.mul_assoc, hRS, Matrix.mul_one]
      exact add_sub_cancel_left B K
    rw [hs]
    exact hK
