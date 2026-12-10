-- Prove2me | solution 1 for CurvedGaugeTricklingDown.curved_rules_out_eigenvalue_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:07:35.918113+00:00
-- url     : https://prove2.me/submissions/25fd51c1-8127-4f87-b567-2c9a12825a88

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (D k m : Int) (hD : D > 0) (hk : k > 0) :
    (k + m - D) * D * D + D * D * D - D * D * m = k * D * D ∧ k * D * D > 0 := by
  constructor
  · grind
  · have hD2 : D * D > 0 := Int.mul_pos hD hD
    have hmul : k * (D * D) > 0 := Int.mul_pos hk hD2
    grind
