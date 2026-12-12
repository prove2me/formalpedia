-- Prove2me | solution 1 for MindUploadLiterature.Covariance.rotation_family
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:13:51.397368+00:00
-- url     : https://prove2.me/submissions/fefc1714-be65-465f-9b5e-b1c30310516d

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_78.Def_MLF_Covariance
open scoped BigOperators

open MindUploadLiterature.Covariance
theorem solution (a : ℝ) (ha : 0 < a) :
    (∀ w : ℝ, Balance (Rotation a w) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((2 * a) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    Function.Injective (Rotation a) ∧
    (∀ (w : ℝ) (x : Fin 2 → ℝ), x ≠ 0 →
      (∑ i, x i * ((Rotation a w).mulVec x) i) < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    unfold Balance
    rw [Matrix.mul_one, Matrix.one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Rotation, Matrix.one_apply] <;> ring
  · intro u v h
    have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) h
    simpa [Rotation] using h'
  · intro w x hx
    have hs : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_cases h0 : x 0 = 0
      · have h1 : x 1 ≠ 0 := by
          intro h
          apply hx
          funext i
          fin_cases i
          · exact h0
          · exact h
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    calc
      _ = -(a * (x 0 ^ 2 + x 1 ^ 2)) := by
        simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Rotation]
        ring
      _ < 0 := neg_neg_of_pos (mul_pos ha hs)
