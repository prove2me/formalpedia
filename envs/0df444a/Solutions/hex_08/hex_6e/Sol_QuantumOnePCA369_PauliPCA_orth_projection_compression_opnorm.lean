-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.orth_projection_compression_opnorm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:12:11.213741+00:00
-- url     : https://prove2.me/submissions/dbffc3a3-4040-4a99-b126-bb6f02d6e4f7

import Mathlib
open Matrix
open scoped Matrix.Norms.L2Operator
namespace QuantumOnePCA369.PauliPCA.PJaux
variable {n : Type} [Fintype n] [DecidableEq n]
lemma proj_norm_le_one (P : Matrix n n ℂ) (hP : P.IsHermitian) (hPP : P * P = P) : ‖P‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self P
  rw [hP.eq, hPP] at h
  rcases eq_or_ne ‖P‖ 0 with h0 | h0
  · rw [h0]; norm_num
  · have : ‖P‖ = 1 := by
      have h' : ‖P‖ * 1 = ‖P‖ * ‖P‖ := by rw [mul_one]; exact h
      exact (mul_left_cancel₀ h0 h').symm
    rw [this]
theorem compression (P A : Matrix n n ℂ) (hP : P.IsHermitian) (hPP : P * P = P) :
    ‖P‖ ≤ 1 ∧ ‖1 - P‖ ≤ 1 ∧ ‖P * A * P‖ ≤ ‖A‖ ∧ ‖(1 - P) * A * (1 - P)‖ ≤ ‖A‖ ∧
      ‖(1 - P) * A‖ ≤ ‖A‖ := by
  have hQ : (1 - P).IsHermitian := isHermitian_one.sub hP
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, hPP, one_mul, mul_one, one_mul]; abel
  have h1 := proj_norm_le_one P hP hPP
  have h2 := proj_norm_le_one (1 - P) hQ hQQ
  have hcomp : ∀ Q : Matrix n n ℂ, ‖Q‖ ≤ 1 → ‖Q * A * Q‖ ≤ ‖A‖ := by
    intro Q hQ1
    calc ‖Q * A * Q‖ ≤ ‖Q * A‖ * ‖Q‖ := norm_mul_le _ _
      _ ≤ (‖Q‖ * ‖A‖) * ‖Q‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (1 * ‖A‖) * 1 := by gcongr
      _ = ‖A‖ := by ring
  refine ⟨h1, h2, hcomp P h1, hcomp _ h2, ?_⟩
  calc ‖(1 - P) * A‖ ≤ ‖1 - P‖ * ‖A‖ := norm_mul_le _ _
    _ ≤ 1 * ‖A‖ := by gcongr
    _ = ‖A‖ := one_mul _
end QuantumOnePCA369.PauliPCA.PJaux
open Matrix in
open scoped Matrix.Norms.L2Operator in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (P A : Matrix n n ℂ), P.IsHermitian → P * P = P → ‖P‖ ≤ 1 ∧ ‖1 - P‖ ≤ 1 ∧ ‖P * A * P‖ ≤ ‖A‖ ∧ ‖(1 - P) * A * (1 - P)‖ ≤ ‖A‖ ∧ ‖(1 - P) * A‖ ≤ ‖A‖ := by
  intro n _ _ P A hP hPP
  exact QuantumOnePCA369.PauliPCA.PJaux.compression P A hP hPP
