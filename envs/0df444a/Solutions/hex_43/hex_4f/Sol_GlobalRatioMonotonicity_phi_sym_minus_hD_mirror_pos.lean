-- Prove2me | solution 1 for GlobalRatioMonotonicity.phi_sym_minus_hD_mirror_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:36:24.552473+00:00
-- url     : https://prove2.me/submissions/1e39fa7d-15ec-4fb5-8bbc-47a603f697b8

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM
import Theorems.hex_d2.hex_e5.Thm_GlobalRatioMonotonicity_phi_sym_minus_hD_mirror

open GlobalRatioMonotonicity

theorem solution {Pp Qp : Rat}
    (hP0 : 0 ≤ Pp) (hP1 : Pp ≤ 8 / 25) (hQ0 : 0 ≤ Qp) (hQ1 : Qp ≤ 8 / 25) :
    7 / 100 < phiSym (1 - Pp) (1 - Qp) - (19 / 20 : Rat) * dPoly (1 - Pp) (1 - Qp) := by
  have _ := hP0
  have _ := hQ0
  rw [phi_sym_minus_hD_mirror]
  have ha : 0 ≤ (8 / 25 - Pp) * (79 / 10 - 4 * (8 / 25 + Pp) - 4 * Qp) :=
    Rat.mul_nonneg (by grind) (by grind)
  have hb : 0 ≤ (8 / 25 - Qp) * (79 / 10 - 4 * (8 / 25 + Qp) - 4 * (8 / 25)) :=
    Rat.mul_nonneg (by grind) (by grind)
  grind
