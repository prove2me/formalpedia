-- Prove2me | solution 1 for DenseClusteringDyadicV3.dyadic_cauchy_schwarz_step_2d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:49:48.884966+00:00
-- url     : https://prove2.me/submissions/143449e7-3744-4a7d-bf48-5769ddb22b34

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE
import Theorems.hex_5e.hex_93.Thm_DenseClusteringDyadicV3_symmetric_even_time_norm_sq

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution (A : Mat2) (hsym : A.a12 = A.a21) (v1 v2 : Int) :
    (normSq2 (Mat2.apply A v1 v2)) ^ 2 ≤
    normSq2 (v1, v2) * normSq2 (Mat2.apply (Mat2.mul A A) v1 v2) := by
  have heq := symmetric_even_time_norm_sq A hsym v1 v2
  rw [← heq]
  let w := Mat2.apply (Mat2.mul A A) v1 v2
  have hlagrange : normSq2 (v1, v2) * normSq2 w - (dot2 (v1, v2) w) ^ 2 =
      (v1 * w.2 - v2 * w.1) * (v1 * w.2 - v2 * w.1) := by
    simp only [normSq2, dot2]
    grind
  have hsq : 0 ≤ (v1 * w.2 - v2 * w.1) * (v1 * w.2 - v2 * w.1) := by
    by_cases h : 0 ≤ v1 * w.2 - v2 * w.1
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -(v1 * w.2 - v2 * w.1) := by omega
      have hmul := Int.mul_nonneg hn hn
      grind
  show (dot2 (v1, v2) w) ^ 2 ≤ normSq2 (v1, v2) * normSq2 w
  omega
