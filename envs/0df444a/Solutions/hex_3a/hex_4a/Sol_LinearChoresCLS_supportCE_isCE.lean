-- Prove2me | solution 1 for LinearChoresCLS.supportCE_isCE
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:19:38.389138+00:00
-- url     : https://prove2.me/submissions/912ee5a4-86d0-42db-9446-076685e5bb70

import Definitions.hex_0b.hex_a9.Def_LinearChoresCLS_SupportCE

set_option autoImplicit false

open scoped BigOperators
open Finset
open LinearChoresCLS

theorem solution {N M : Type*} [Fintype N] [Fintype M]
    {F : ChoresMarket N M} {p : M → ℝ} {ν : N → ℝ} {z : N → M → ℝ}
    (h : F.SupportCE p ν z) : F.IsCE p z := by
  classical
  rcases h with ⟨hp, hν, hz, hbound, hcomp, hearn, hclear⟩
  refine ⟨hp, hz, ?_, hclear⟩
  intro a
  refine ⟨hz a, (hearn a).symm.le, ?_⟩
  intro y hy hyearn
  calc
    (∑ j, F.disutil a j * z a j) = ∑ j, (ν a * p j) * z a j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hzero : z a j = 0
      · simp only [hzero, mul_zero]
      · rw [hcomp a j (lt_of_le_of_ne (hz a j) (Ne.symm hzero))]
    _ = ν a * (∑ j, p j * z a j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_assoc _ _ _
    _ = ν a * F.earn a := by rw [hearn a]
    _ ≤ ν a * (∑ j, p j * y j) := mul_le_mul_of_nonneg_left hyearn (hν a)
    _ = ∑ j, (ν a * p j) * y j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact (mul_assoc _ _ _).symm
    _ ≤ ∑ j, F.disutil a j * y j := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (hbound a j) (hy j)

#print axioms solution
