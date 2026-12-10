-- Prove2me | solution 1 for QuantumImmunology.T24_mub_stealth_rational_witness_d2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:38:58.66875+00:00
-- url     : https://prove2.me/submissions/56d6aa11-f0cf-4ad5-bc08-fea0a319d277

import Mathlib.Tactic.NormNum
theorem solution :
    let alpha2 := (4 : Int)
    let g2 := (3 : Int)
    let d := (2 : Int)
    let p4 := (3 : Int)
    d * alpha2 * (p4 * p4) - 4 * d * (alpha2 - g2) * p4 - 16 * g2 = 0 := by
  intro alpha2 g2 d p4
  simp only [alpha2, g2, d, p4]
  norm_num
