-- Prove2me | solution 1 for V7.failed_gradientGuard_lt_trueScale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:25.573963+00:00
-- url     : https://prove2.me/submissions/49727c1e-8073-457c-aa88-bab663267ee0

import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_47.hex_89.Def_V7_Proofs_GuardAdapters
import Theorems.hex_12.hex_4c.Thm_V7_gradientGuard_of_scale_ge

set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution {p L M : ℝ}
    (inst : PositiveInstance p d x0) (hL : inst.L = L)
    (x y : Point d) (hfail : ¬ GradientGuard p M inst.oracle x y) :
    M < L := by
  by_contra hnot
  exact hfail (gradientGuard_of_scale_ge inst (le_of_not_gt hnot) hL x y)
end V7
