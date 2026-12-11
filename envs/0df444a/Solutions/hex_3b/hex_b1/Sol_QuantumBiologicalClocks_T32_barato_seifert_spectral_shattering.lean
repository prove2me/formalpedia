-- Prove2me | solution 1 for QuantumBiologicalClocks.T32_barato_seifert_spectral_shattering
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:17:00.992284+00:00
-- url     : https://prove2.me/submissions/edf4cab6-12be-406d-ae15-41cb642e36ac

import Mathlib.Tactic

theorem solution :
    (64 * 1 * 1 - (1 - 0) * (1 - 0)) * 3 > (3 * 1 + 0) * (3 * 1 + 0) * 1 := by 
  first
    | (intros; simp only []; constructor <;> nlinarith [sq_nonneg (a*a-6*a-3), sq_nonneg a, sq_nonneg (1:Int)])
    | omega
    | (intros; ring)
    | (intros; nlinarith [sq_nonneg (y - (1 + a)), sq_nonneg (a-1), sq_nonneg y, mul_nonneg ha (sq_nonneg (y-(1+a))), mul_nonneg ha (sq_nonneg y)])
    | (norm_num)
    | (intros; constructor <;> omega)
    | (intros; nlinarith [sq_nonneg (S - two_gp), sq_nonneg Om, mul_pos hOm hOm])
