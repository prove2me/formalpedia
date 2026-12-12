-- Prove2me | solution 1 for YM247.deconfinement_gap_reduction
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:21:23.690468+00:00
-- url     : https://prove2.me/submissions/6342b1e9-278f-4e1a-a4e7-e3ad49c58ce8

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution (betaF gamma Q r s : Int) (hg : 0 ≤ gamma) :
    (betaF - 2 * gamma) * Q * (Q - r) ≤
      (betaF - gamma) * (Q * Q) - (betaF * Q * r - gamma * (r * r + s * s)) := by
  have e : (betaF - gamma) * (Q * Q) - (betaF * Q * r - gamma * (r * r + s * s)) - (betaF - 2 * gamma) * Q * (Q - r) = gamma * ((Q - r) * (Q - r) + s * s) := by grind
  have h1 : 0 ≤ (Q - r) * (Q - r) := by
    rcases Int.le_total 0 (Q - r) with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have h2 : 0 ≤ s * s := by
    rcases Int.le_total 0 s with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have := Int.mul_nonneg hg (Int.add_nonneg h1 h2)
  omega
