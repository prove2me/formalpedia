-- Prove2me | solution 2 for TowardsGRH_LW56e2_b83dbbd.dirichlet_zero_free_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T03:14:31.301897+00:00
-- url     : https://prove2.me/submissions/16fc90f4-3dea-4477-8048-db9293c8825f

import Theorems.hex_46.hex_e6.Thm_TowardsGRH_08749570697994_dirichlet_zero_free_bound

open scoped DirichletCharacter

theorem solution {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (0.8749570698 : ℝ) < s.re)
    (hpole : ¬ (χ = 1 ∧ s = 1)) : DirichletCharacter.LFunction χ s ≠ 0 :=
  TowardsGRH_08749570697994.dirichlet_zero_free_bound χ
    (lt_trans (by norm_num : (0.8749570697994 : ℝ) < 0.8749570698) hs) hpole
