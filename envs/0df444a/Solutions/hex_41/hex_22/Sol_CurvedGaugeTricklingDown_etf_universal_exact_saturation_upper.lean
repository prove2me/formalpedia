-- Prove2me | solution 1 for CurvedGaugeTricklingDown.etf_universal_exact_saturation_upper
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:07:47.517692+00:00
-- url     : https://prove2.me/submissions/37a555ac-2aab-4bab-8e1b-a200680e195b

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (n rho1 rho2 : Int)
    (hprod : rho1 * rho2 = -(n - 1)) :
    let m := n - 1
    let d := n - 2
    (-rho2) * rho1 * rho1 + d * m * rho1 - m * m * rho1 = 0 := by
  have h1 : (-rho2) * rho1 = n - 1 := by grind
  have h2 : (-rho2) * rho1 * rho1 = (n - 1) * rho1 := by rw [h1]
  grind
