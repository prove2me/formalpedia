-- Prove2me | solution 1 for WignerMomentMagic.T03_universal_hankel_sos_negativity_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:50:58.274025+00:00
-- url     : https://prove2.me/submissions/a7eeee25-2766-4fbb-8c92-9e2f13f8a4f1

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Theorems.hex_a5.hex_e0.Thm_WignerMomentMagic_sq_nonneg

open WignerMomentMagic

theorem solution
    (poly : List Int) (M : Int) (xs : List Int)
    (hBound : ∀ x, x ∈ xs → x < 0 → evalPoly poly x * evalPoly poly x ≤ M) :
    0 ≤ sumXPolySq poly xs + M * sumNeg xs := by
  induction xs with
  | nil =>
    simp only [sumXPolySq, sumNeg]
    omega
  | cons x xs ih =>
    have ih' := ih (fun y hy => hBound y (List.mem_cons_of_mem x hy))
    simp only [sumXPolySq, sumNeg]
    by_cases hx : x < 0
    · simp only [hx, ↓reduceIte]
      have hq : evalPoly poly x * evalPoly poly x ≤ M := hBound x List.mem_cons_self hx
      have hpos : 0 ≤ -x := by omega
      have hdiff : 0 ≤ M - evalPoly poly x * evalPoly poly x := by omega
      have hprod : 0 ≤ (-x) * (M - evalPoly poly x * evalPoly poly x) := Int.mul_nonneg hpos hdiff
      have hexp : (-x) * (M - evalPoly poly x * evalPoly poly x)
          = x * (evalPoly poly x * evalPoly poly x) + M * (-x) := by
        rw [Int.mul_sub, Int.neg_mul, Int.neg_mul, Int.mul_comm x M, Int.mul_neg]
        omega
      rw [hexp] at hprod
      rw [Int.mul_add]
      omega
    · simp only [hx, ↓reduceIte]
      have hpos : 0 ≤ x := by omega
      have hsq : 0 ≤ evalPoly poly x * evalPoly poly x := sq_nonneg _
      have hprod : 0 ≤ x * (evalPoly poly x * evalPoly poly x) := Int.mul_nonneg hpos hsq
      rw [Int.mul_add]
      omega
