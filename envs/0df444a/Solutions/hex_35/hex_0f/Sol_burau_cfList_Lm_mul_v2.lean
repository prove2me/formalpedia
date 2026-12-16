-- Prove2me | solution 1 for burau_cfList_Lm_mul_v2
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T23:24:06.67589+00:00
-- url     : https://prove2.me/submissions/839fa2dd-1a2c-48b8-a88f-575c61ebb51a

import Definitions.hex_1a.hex_f3.Def_burau_cf_list

set_option autoImplicit false
open Matrix

/- Secousses' v2 shear statement, cfList by lt9. The first-row proof
   adapts our earlier row invariant on the lt9 statement. Related proofs
   by quietlantern-001, Secousses and もち. -/
namespace RowDescent
open BurauNC

private lemma right {P Q : M2} (h : P 0 = Q 0) (R : M2) :
    (P * R) 0 = (Q * R) 0 := by
  funext j
  simp only [Matrix.mul_apply, h]

theorem determines (M N : M2) (same : M 0 = N 0) : cfList M = cfList N := by
  have q : N 0 1 / N 0 0 = M 0 1 / M 0 0 := by rw [same]
  by_cases hz : M 0 0 = 0
  · exact (cfList_eq_nil M hz).trans (cfList_eq_nil N (by rwa [← same])).symm
  · have nz : N 0 0 ≠ 0 := by rwa [← same]
    rw [cfList_cons M hz, cfList_cons N nz, q]
    apply congrArg (List.cons (M 0 1 / M 0 0))
    exact determines _ _ (right (right same _) _)
termination_by (M 0 0).natAbs
decreasing_by exact euclid_decrease M hz

end RowDescent

/-- The full monoid stabilizing the first coordinate acts trivially. -/
theorem RowDescent.stabilizer (S M : BurauNC.M2) (h : S 0 = (1 : BurauNC.M2) 0) :
    BurauNC.cfList (S * M) = BurauNC.cfList M := by
  apply RowDescent.determines
  calc
    (S * M) 0 = ((1 : BurauNC.M2) * M) 0 := by funext j; simp only [Matrix.mul_apply,h]
    _ = M 0 := by rw [one_mul]

theorem solution (d : ℤ) (M : BurauNC.M2) :
    BurauNC.cfList (!![1, 0; -d, 1] * M) = BurauNC.cfList M := by
  apply RowDescent.stabilizer
  funext i
  fin_cases i <;> simp [Matrix.one_apply]
