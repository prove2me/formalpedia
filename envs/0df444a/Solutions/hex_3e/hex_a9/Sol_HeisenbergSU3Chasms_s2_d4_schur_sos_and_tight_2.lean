-- Prove2me | solution 2 for HeisenbergSU3Chasms.s2_d4_schur_sos_and_tight
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:08:00.390802+00:00
-- url     : https://prove2.me/submissions/11986488-fa4d-4d43-b4a8-02919252fe03

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_29.hex_18.Thm_HeisenbergSU3Chasms_rat_sq_nonneg

open HeisenbergSU3Chasms

theorem solution (x1 x2 z1 z2 : Rat) :
    let Q := 2 * (x1 + x2) * (z1 + z2)
    let N := x1*x1 + x2*x2 + z1*z1 + z2*z2
    0 ≤ Q - (-2) * N ∧ (2 * (1 + 1) * (-1 + (-1)) = (-2 : Rat) * 4) := by
  constructor
  · have hid : 2 * (x1 + x2) * (z1 + z2) - (-2) * (x1*x1 + x2*x2 + z1*z1 + z2*z2) =
        (x1 - x2)*(x1 - x2) + (z1 - z2)*(z1 - z2) + (x1 + x2 + z1 + z2)*(x1 + x2 + z1 + z2) := by grind
    rw [hid]
    have h1 := rat_sq_nonneg (x1 - x2)
    have h2 := rat_sq_nonneg (z1 - z2)
    have h3 := rat_sq_nonneg (x1 + x2 + z1 + z2)
    grind
  · grind
