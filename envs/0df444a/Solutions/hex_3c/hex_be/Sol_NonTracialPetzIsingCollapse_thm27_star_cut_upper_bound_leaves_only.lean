-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm27_star_cut_upper_bound_leaves_only
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:01:56.6088+00:00
-- url     : https://prove2.me/submissions/08e627c8-e966-44b4-86f1-5e1439c9335e

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (k p : Int) (hk : k ≥ 1) (hp1 : p ≥ 1) (hpk : p ≤ k) :
    p * (k + 1) ≤ k * k * (p + 1) := by
  have hpk2 : p * k ≤ k * k := Int.mul_le_mul hpk (by omega) (by omega) (by omega)
  have h2 : k * k * (p + 1) - p * (k + 1) = (k * k - p * k) + p * (k * k - 1) := by grind
  have h3 : k * k ≥ 1 := Int.mul_le_mul hk hk (by omega) (by omega)
  have h4 : p * (k * k - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  omega
