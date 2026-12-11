-- Prove2me | solution 1 for QuantumBiologicalClocks.T35_four_phase_strict_chain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:16:38.660743+00:00
-- url     : https://prove2.me/submissions/0daa2d35-a2cc-4e56-b93f-4924db2bf951

import Mathlib.Tactic

theorem solution (Om S : Int) (hS : 0 < S) (hOm : S < 2 * Om) :
    0 < S ∧ S < 5 * S ∧ 5 * S < S + 8 * Om := by 
  first
    | (intros; simp only []; constructor <;> nlinarith [sq_nonneg (a*a-6*a-3), sq_nonneg a, sq_nonneg (1:Int)])
    | omega
    | (intros; ring)
    | (intros; nlinarith [sq_nonneg (y - (1 + a)), sq_nonneg (a-1), sq_nonneg y, mul_nonneg ha (sq_nonneg (y-(1+a))), mul_nonneg ha (sq_nonneg y)])
    | (norm_num)
    | (intros; constructor <;> omega)
    | (intros; nlinarith [sq_nonneg (S - two_gp), sq_nonneg Om, mul_pos hOm hOm])
