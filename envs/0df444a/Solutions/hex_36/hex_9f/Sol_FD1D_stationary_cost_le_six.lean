-- Prove2me | solution 1 for FD1D.stationary_cost_le_six
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:36:11.358004+00:00
-- url     : https://prove2.me/submissions/cdcc0fb9-848d-4a3d-affd-e73ee2f73e84

import Definitions.hex_5c.hex_65.Def_FD1D_Basic
import Definitions.hex_25.hex_1b.Def_FD1D_Arithmetic
import Theorems.hex_b3.hex_99.Thm_FD1D_stationary_sqrt_term_le

set_option autoImplicit true
open FD1D
noncomputable section
namespace FD1D
theorem _root_.solution
    {a m H cell cost : ℝ}
    (ha : 0 ≤ a) (hm : 0 < m)
    (hcell : cell ≤ 2 * a / m)
    (hH0 : 1 / m ^ 2 ≤ H)
    (hH : H ≤ 206 / (3 * m ^ 2))
    (hcost :
      cost ≤ cell +
        a / Real.sqrt 6 * Real.sqrt (H - 1 / m ^ 2)) :
    cost ≤ 6 * a / m := by
  have hsqrt := stationary_sqrt_term_le hm hH0 hH
  have hterm :
      a / Real.sqrt 6 * Real.sqrt (H - 1 / m ^ 2) ≤
        a * (4 / m) := by
    calc
      a / Real.sqrt 6 * Real.sqrt (H - 1 / m ^ 2) =
          a * (Real.sqrt (H - 1 / m ^ 2) / Real.sqrt 6) := by ring
      _ ≤ a * (4 / m) := mul_le_mul_of_nonneg_left hsqrt ha
  calc
    cost ≤ cell +
        a / Real.sqrt 6 * Real.sqrt (H - 1 / m ^ 2) := hcost
    _ ≤ 2 * a / m + a * (4 / m) := add_le_add hcell hterm
    _ = 6 * a / m := by ring
end FD1D
