-- Prove2me | solution 1 for Kyprianou.Ch06.defectiveRenewalSeriesRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:21:33.889167+00:00
-- url     : https://prove2.me/submissions/560a2d7f-5082-4de9-baa3-550984d56d55

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped BigOperators
set_option autoImplicit false

/-- The scalar generating series of a defective renewal sequence. -/
theorem solution (a b : Nat → Complex)
    (hb0 : b 0 = 1)
    (hrec : ∀ n : Nat, b (n+1) = ∑ j ∈ Finset.range (n+1), a j * b (n-j))
    (ha : Summable (fun n => ‖a n‖))
    (hb : Summable (fun n => ‖b n‖)) :
    (1 - ∑' n, a n) ≠ 0 ∧
      (∑' n, b n) = 1 / (1 - ∑' n, a n) := by
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha hb
  simp_rw [← hrec] at hprod
  have hsplit := hb.of_norm.tsum_eq_zero_add
  rw [hb0] at hsplit
  have he : (1 - ∑' n, a n) * (∑' n, b n) = 1 := by
    rw [sub_mul, one_mul, hprod]
    rw [hsplit]
    ring
  have hn : (1 - ∑' n, a n) ≠ 0 := by
    intro h
    rw [h,zero_mul] at he
    exact zero_ne_one he
  refine ⟨hn,?_⟩
  apply (eq_div_iff hn).2
  rwa [mul_comm]
