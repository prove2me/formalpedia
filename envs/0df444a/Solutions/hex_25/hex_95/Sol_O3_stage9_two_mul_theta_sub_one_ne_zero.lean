-- Prove2me | solution 1 for O3.stage9_two_mul_theta_sub_one_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:43.391947+00:00
-- url     : https://prove2.me/submissions/34f9971b-e1b0-4eba-8b73-3b1cc6897805

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Theorems.hex_17.hex_bd.Thm_O3_stage9_two_mul_theta_sub_one_pos

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (n i : ℕ) :
    2 * stage9Theta n i - 1 ≠ 0 :=
  (stage9_two_mul_theta_sub_one_pos n i).ne'
end O3
