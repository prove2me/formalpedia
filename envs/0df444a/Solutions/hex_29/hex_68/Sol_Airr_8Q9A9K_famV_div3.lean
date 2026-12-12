-- Prove2me | solution 1 for Airr_8Q9A9K.famV_div3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:24:14.342511+00:00
-- url     : https://prove2.me/submissions/b47b8cda-3d45-49a3-b348-8d68726f846a

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K
import Theorems.hex_76.hex_cb.Thm_Airr_8Q9A9K_int_pow_emod

open Airr_8Q9A9K

theorem solution (x y z27 : Int) (hy3 : ¬(3 ∣ y))
    (heq27 : x ^ 3 + y ^ 4 = 27 * z27) : (x + 1) % 3 = 0 := by
  have hmod3 : (x ^ 3 + y ^ 4) % 3 = 0 := by omega
  rw [Int.add_emod, int_pow_emod x 3 3, int_pow_emod y 4 3] at hmod3
  have hy_r : y % 3 = 1 ∨ y % 3 = 2 := by
    have : y % 3 ≠ 0 := fun h => hy3 ⟨y / 3, by omega⟩
    omega
  have hx_r : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hy_r with h_y | h_y <;> rw [h_y] at hmod3 <;>
    (rcases hx_r with h_x | h_x | h_x <;> rw [h_x] at hmod3 <;> omega)
