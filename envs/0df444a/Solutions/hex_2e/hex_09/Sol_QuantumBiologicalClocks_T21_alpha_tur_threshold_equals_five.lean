-- Prove2me | solution 1 for QuantumBiologicalClocks.T21_alpha_tur_threshold_equals_five
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:16:16.422461+00:00
-- url     : https://prove2.me/submissions/1ca93faa-a5ab-400b-bd2e-bd51a1b52ae1

import Mathlib.Tactic

theorem solution (p q : Int) (_hq : 0 < q) :
    (3 * (3 * q + p) ≤ 4 * (q + p) ↔ 5 * q ≤ p) ∧
    (3 * (3 * q + p) > 4 * (q + p) ↔ p < 5 * q) := by 
  first
    | (intros; simp only []; constructor <;> nlinarith [sq_nonneg (a*a-6*a-3), sq_nonneg a, sq_nonneg (1:Int)])
    | omega
    | (intros; ring)
    | (intros; nlinarith [sq_nonneg (y - (1 + a)), sq_nonneg (a-1), sq_nonneg y, mul_nonneg ha (sq_nonneg (y-(1+a))), mul_nonneg ha (sq_nonneg y)])
    | (norm_num)
    | (intros; constructor <;> omega)
    | (intros; nlinarith [sq_nonneg (S - two_gp), sq_nonneg Om, mul_pos hOm hOm])
