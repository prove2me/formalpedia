-- Prove2me | solution 2 for SensitivityCampaign.reach_2144008714
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:01:20.859238+00:00
-- url     : https://prove2.me/submissions/34100619-38f7-420c-b9e2-efbba70b7c47
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_4d.hex_18.Thm_SensitivityProfileCycle_cofinal_215_certificates
import Theorems.hex_dd.hex_31.Thm_SensitivityProfileCycle_finite_seeds
import Theorems.hex_06.hex_de.Thm_SensitivityCampaign_finite_certificate

open Real

private lemma absorb (C R G : ℕ) (hc : 1 < C) (hr : 1 < R) (hg : 1 < G)
    (rate : R ^ 386 ≤ G ^ 180) :
    ∃ t : ℕ, 1 < C * R^t ∧ 1 < G^t ∧
      (((C * R^t : ℕ) : ℝ) ^ (2.144008714 : ℝ) ≤ ((G^t : ℕ) : ℝ)) := by
  have cr : (1:ℝ) < C := by exact_mod_cast hc
  have rr : (1:ℝ) < R := by exact_mod_cast hr
  have gr : (1:ℝ) < G := by exact_mod_cast hg
  have z : (R : ℝ)^386 ≤ (G : ℝ)^180 := by exact_mod_cast rate
  have hlog := Real.log_le_log (by positivity) z
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have gap : 0 < log G - 2.144008714 * log R := by
    linarith only [hlog, Real.log_pos rr]
  obtain ⟨j,hj⟩ := exists_nat_gt
    (2.144008714 * log C / (log G - 2.144008714 * log R))
  have h := (div_lt_iff₀ gap).mp hj
  refine ⟨j+1, hc.trans_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))),
    Nat.one_lt_pow (Nat.succ_ne_zero _) hg, ?_⟩
  push_cast
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  linarith only [h,gap]

theorem solution : SensitivityCampaign.AchievesExponent (2.144008714 : ℝ) := by
  obtain ⟨c, hr, rate⟩ := SensitivityProfileCycle.cofinal_215_certificates 8
  obtain ⟨C, hc, seeds⟩ := SensitivityProfileCycle.finite_seeds c
  have hg : 1 < c.vertices ^ c.period :=
    Nat.one_lt_pow (Nat.ne_of_gt c.period_pos) c.vertices_gt_one
  obtain ⟨t, hA, hB, hpow⟩ := absorb C c.radius (c.vertices ^ c.period) hc hr hg rate
  obtain ⟨n, f, hs, hb⟩ := seeds t
  exact SensitivityCampaign.finite_certificate f (fun _ => false) _ _ _ hA hB
    (by norm_num) hs hb hpow
