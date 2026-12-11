-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm17_kms_exact_diagonal_positivity_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:59:20.716912+00:00
-- url     : https://prove2.me/submissions/fada935d-00f6-417b-b29e-5cdc99695b8b

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (w dxy : Int) (hw : w ≥ 1) (hd : -w ≤ dxy) :
    4 * w * w + dxy ≥ 3 * w := by
  have hw2 : w * w ≥ w := by
    have : w * w - w = w * (w - 1) := by grind
    have hnn : w * (w - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    omega
  have h4 : 4 * w * w = 4 * (w * w) := by grind
  omega
