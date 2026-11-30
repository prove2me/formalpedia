-- Prove2me | solution 1 for GRH.dirichlet_zero_free_bound
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-20T22:36:23.109688+00:00
-- url     : https://prove2.me/submissions/daae1f01-20e0-40b0-984d-86ba2bb1d4f6

import Theorems.hex_df.hex_d6.Thm_AlpoGeChallenge_LFunction_eq_zero_re_of_isPrimitive
import Theorems.hex_60.hex_79.Thm_GRH_grh_critical_line_iff

theorem solution
    {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (1 / 2 : ℝ) < s.re)
    (hpole : ¬ (χ = 1 ∧ s = 1)) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  GRH.grh_critical_line_iff.mp AlpoGeChallenge.LFunction_eq_zero_re_of_isPrimitive q χ s hs hpole
