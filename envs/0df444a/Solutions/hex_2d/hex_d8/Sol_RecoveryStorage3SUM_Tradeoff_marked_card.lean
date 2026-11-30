-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.marked_card
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:36:04.757462+00:00
-- url     : https://prove2.me/submissions/a5862a70-8477-4f94-87d3-0b85732c0ffc

import Mathlib
import Definitions.hex_59.hex_01.Def_RecoveryStorage3SUM_Adaptive_Construction

set_option autoImplicit false

open RecoveryStorage3SUM.Adaptive in
theorem solution (R B : Finset ℤ) (n δ : ℝ) (hn : 0 < n) (hR : (R.card : ℝ) ≤ 3 * n ^ (1 - δ))
    (hB : (B.card : ℝ) ≤ n) :
    (markedSet R B).card ≤ R.card * B.card ∧
      ((markedSet R B).card : ℝ) ≤ 3 * n ^ (2 - δ) := by
  have h1 : (markedSet R B).card ≤ R.card * B.card := by
    unfold markedSet
    exact Finset.card_image_le.trans (Finset.card_product R B).le
  refine ⟨h1, ?_⟩
  have hpow : n ^ (1 - δ) * n = n ^ (2 - δ) := by
    rw [← Real.rpow_add_one hn.ne']; congr 1; ring
  have hx : 0 ≤ 3 * n ^ (1 - δ) := by positivity
  calc ((markedSet R B).card : ℝ) ≤ (R.card : ℝ) * B.card := by exact_mod_cast h1
    _ ≤ 3 * n ^ (1 - δ) * n :=
        mul_le_mul hR hB (Nat.cast_nonneg _) hx
    _ = 3 * n ^ (2 - δ) := by rw [mul_assoc, hpow]
