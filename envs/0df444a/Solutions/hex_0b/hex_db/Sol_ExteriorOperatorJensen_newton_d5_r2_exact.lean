-- Prove2me | solution 1 for ExteriorOperatorJensen.newton_d5_r2_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:06:25.967283+00:00
-- url     : https://prove2.me/submissions/2ea774c1-557e-482d-ab3f-5ad04bd6dacc

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS
import Theorems.hex_44.hex_d6.Thm_ExteriorOperatorJensen_am_gm_three_sq

open ExteriorOperatorJensen

theorem solution (u1 u2 u3 : Int) :
    2 * ((u1 + u2 + u3) * (u1 + u2 + u3))
      ≤ 3 * ((u1 + u2 + u3) * (u1 + u2 + u3) - (u1 * u2 + u2 * u3 + u3 * u1)) := by
  have h := am_gm_three_sq u1 u2 u3
  have hexp : (u1 + u2 + u3) * (u1 + u2 + u3)
      = u1 * u1 + u2 * u2 + u3 * u3 + 2 * (u1 * u2 + u2 * u3 + u3 * u1) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add]
    have c1 : u2 * u1 = u1 * u2 := Int.mul_comm u2 u1
    have c2 : u3 * u1 = u1 * u3 := Int.mul_comm u3 u1
    have c3 : u3 * u2 = u2 * u3 := Int.mul_comm u3 u2
    have c4 : u1 * u3 = u3 * u1 := Int.mul_comm u1 u3
    omega
  omega
