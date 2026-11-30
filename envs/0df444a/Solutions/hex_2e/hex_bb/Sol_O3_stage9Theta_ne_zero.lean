-- Prove2me | solution 1 for O3.stage9Theta_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:28.915143+00:00
-- url     : https://prove2.me/submissions/87487b54-ee59-4dfe-8469-36ef49b48d38

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Theorems.hex_c8.hex_41.Thm_O3_stage9Theta_pos

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (n i : ℕ) : stage9Theta n i ≠ 0 :=
  (stage9Theta_pos n i).ne'
end O3
