-- Prove2me | solution 1 for BatchMaxService.Metric.primTree_work_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:56.572589+00:00
-- url     : https://prove2.me/submissions/d2200dd8-a2f6-4d93-83b7-2fb65057cab0

import Definitions.hex_e4.hex_40.Def_BatchMaxService_Metric_PrimTraversal

open BatchMaxService.Metric

theorem P_primLoop_work {n : ℕ} [MetricSpace (Fin n)] :
    ∀ (k : ℕ) (A V : Finset (Fin n)) (E : Finset (Sym2 (Fin n))),
      (primLoop k A V E).2 ≤ k * (40 * (n + 1) ^ 3 + 4 * (n + 1)) + 40 * (n + 1) ^ 3 + 1 := by
  intro k
  induction k with
  | zero => intro A V E; simp [primLoop]
  | succ k ih =>
    intro A V E
    simp only [primLoop]
    split
    · simp only; nlinarith [Nat.zero_le (40 * (n + 1) ^ 3 + 4 * (n + 1))]
    · rename_i u v _
      have := ih A (insert v V) (insert s(u, v) E)
      simp only
      nlinarith

theorem solution {n : ℕ} [MetricSpace (Fin n)] (A : Finset (Fin n)) :
    (primTree A).2 ≤ 100 * (n + 1) ^ 5 := by
  unfold primTree
  split
  · simp only
    have h1 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith [pow_le_pow_right₀ (by omega : 1 ≤ n + 1) (by norm_num : 2 ≤ 5)]
  · rename_i r _
    simp only
    have h := P_primLoop_work n A {r} ∅
    have hx : 1 ≤ n + 1 := by omega
    have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
    have h3 : (n + 1) ^ 3 ≤ (n + 1) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
    have h4 : (n + 1) ^ 4 ≤ (n + 1) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
    have h1 : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    have e1 : n * (40 * (n + 1) ^ 3 + 4 * (n + 1)) ≤ 40 * (n + 1) ^ 4 + 4 * (n + 1) ^ 2 := by
      have : n ≤ n + 1 := by omega
      calc n * (40 * (n + 1) ^ 3 + 4 * (n + 1)) ≤ (n + 1) * (40 * (n + 1) ^ 3 + 4 * (n + 1)) :=
            Nat.mul_le_mul_right _ this
        _ = 40 * (n + 1) ^ 4 + 4 * (n + 1) ^ 2 := by ring
    omega
