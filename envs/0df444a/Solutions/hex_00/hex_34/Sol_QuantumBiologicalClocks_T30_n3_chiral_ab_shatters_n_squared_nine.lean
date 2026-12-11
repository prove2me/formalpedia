-- Prove2me | solution 1 for QuantumBiologicalClocks.T30_n3_chiral_ab_shatters_n_squared_nine
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:15:53.903029+00:00
-- url     : https://prove2.me/submissions/4df11098-911d-4ebc-80c3-2bbbad4f6aa5

import Mathlib.Tactic

theorem solution :
    100 * 2892234231649 > 1133 * 255271002949 ∧
    2892234231649 > 9 * 255271002949 ∧
    2892234231649 > 3 * 255271002949 := by 
  first
    | (intros; simp only []; constructor <;> nlinarith [sq_nonneg (a*a-6*a-3), sq_nonneg a, sq_nonneg (1:Int)])
    | omega
    | (intros; ring)
    | (intros; nlinarith [sq_nonneg (y - (1 + a)), sq_nonneg (a-1), sq_nonneg y, mul_nonneg ha (sq_nonneg (y-(1+a))), mul_nonneg ha (sq_nonneg y)])
    | (norm_num)
    | (intros; constructor <;> omega)
    | (intros; nlinarith [sq_nonneg (S - two_gp), sq_nonneg Om, mul_pos hOm hOm])
