-- Prove2me | solution 1 for Sublemma.MO.mo_137659
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:45:56.294099+00:00
-- url     : https://prove2.me/submissions/4731691f-3516-4aa4-9880-f5917445f96a

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem solution :
    {q : ℝ × ℝ | (q.1 ^ 2 - 1) ^ 2 + (q.2 ^ 2 - 1) ^ 2 = 0} =
      {(1, 1), (1, -1), (-1, 1), (-1, -1)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have h1 : (x ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have h2 : (y ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hx : (x - 1) * (x + 1) = 0 := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp h1]
    have hy : (y - 1) * (y + 1) = 0 := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp h2]
    rcases mul_eq_zero.mp hx with hx | hx <;> rcases mul_eq_zero.mp hy with hy | hy
    · left; constructor <;> linarith
    · right; left; constructor <;> linarith
    · right; right; left; constructor <;> linarith
    · right; right; right; constructor <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
