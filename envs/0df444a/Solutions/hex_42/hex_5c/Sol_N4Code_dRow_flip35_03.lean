-- Prove2me | solution 1 for N4Code.dRow_flip35_03
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:48:32.026765+00:00
-- url     : https://prove2.me/submissions/2299ba89-7514-4c89-b7f2-157cf777b9e0

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_a9.hex_00.Thm_N4Code_linear_count_6
import Theorems.hex_b4.hex_d1.Thm_N4Code_linear_dRow0
import Theorems.hex_3c.hex_1e.Thm_N4Code_linear_dRow3
import Theorems.hex_aa.hex_eb.Thm_N4Code_w3_flip35
import Theorems.hex_29.hex_20.Thm_N4Code_w5_flip35
import Theorems.hex_ba.hex_8c.Thm_N4Code_w6_flip35
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ (flip35 y) =
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by
  have hw3le : w_i (linearCode n3 n5 n6) 3 y ≤ n3 := by
    simpa [linear_count_3] using (w_i_le_count (linearCode n3 n5 n6) 3 y)
  have hw5le : w_i (linearCode n3 n5 n6) 5 y ≤ n5 := by
    simpa [linear_count_5] using (w_i_le_count (linearCode n3 n5 n6) 5 y)
  have hw6le : w_i (linearCode n3 n5 n6) 6 y ≤ n6 := by
    simpa [linear_count_6] using (w_i_le_count (linearCode n3 n5 n6) 6 y)
  rw [linear_dRow0 (flip35 y), linear_dRow3 y, w3_flip35, w5_flip35, w6_flip35]
end N4Code
