-- Prove2me | solution 2 for WignerRenyiHermite.t26_clifford_parabola_completed_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:30:50.222596+00:00
-- url     : https://prove2.me/submissions/92b1a221-fd1d-446e-88ee-35497bc0e744

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_ee.hex_12.Thm_WignerRenyiHermite_poly_close

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (N num den : Int) :
    N * (N - 1) * num ^ 2 + N * (den - num) ^ 2 - (N - 1) * den ^ 2
    = (N * num - den) ^ 2 := by
  apply poly_close N num den 0
    (.sub (.add (.mul (.mul (.var 0) (.sub (.var 0) (.const 1))) (.pow (.var 1) 2))
                (.mul (.var 0) (.pow (.sub (.var 2) (.var 1)) 2)))
          (.mul (.sub (.var 0) (.const 1)) (.pow (.var 2) 2)))
    (.pow (.sub (.mul (.var 0) (.var 1)) (.var 2)) 2) <;> rfl
