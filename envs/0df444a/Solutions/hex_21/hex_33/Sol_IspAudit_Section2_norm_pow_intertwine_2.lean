-- Prove2me | solution 2 for IspAudit.Section2.norm_pow_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T09:00:00.422293+00:00
-- url     : https://prove2.me/submissions/e84c6be5-73e9-46a8-b607-245b0ed312da

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Algebra.Group.Embedding
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Polynomial Module
open scoped InnerProductSpace
theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F) (W : F →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (j : ℕ) :
    ‖(A ^ j) ∘L W - W ∘L (B ^ j)‖ ≤ j * ‖A ∘L W - W ∘L B‖ := by
  have hpow : ∀ n : ℕ, ‖B ^ n‖ ≤ 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [pow_succ]
      calc ‖B ^ n * B‖ ≤ ‖B ^ n‖ * ‖B‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul ih hB (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  induction j with
  | zero =>
    have : (A ^ 0) ∘L W - W ∘L (B ^ 0) = 0 := by
      ext x; simp [pow_zero]
    rw [this]; simp
  | succ n ih =>
    have key : (A ^ (n+1)) ∘L W - W ∘L (B ^ (n+1)) =
        A ∘L ((A ^ n) ∘L W - W ∘L (B ^ n)) + (A ∘L W - W ∘L B) ∘L (B ^ n) := by
      ext x
      simp only [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, map_sub]
      abel
    rw [key]
    set D := A ∘L W - W ∘L B
    have h1 : ‖A ∘L ((A ^ n) ∘L W - W ∘L (B ^ n))‖ ≤ n * ‖D‖ :=
      calc _ ≤ ‖A‖ * ‖(A ^ n) ∘L W - W ∘L (B ^ n)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (n * ‖D‖) := mul_le_mul hA ih (norm_nonneg _) zero_le_one
        _ = n * ‖D‖ := one_mul _
    have h2 : ‖D ∘L (B ^ n)‖ ≤ ‖D‖ :=
      calc _ ≤ ‖D‖ * ‖B ^ n‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖D‖ * 1 := mul_le_mul_of_nonneg_left (hpow n) (norm_nonneg _)
        _ = ‖D‖ := mul_one _
    push_cast
    linarith [norm_add_le (A ∘L ((A ^ n) ∘L W - W ∘L (B ^ n))) (D ∘L (B ^ n))]
