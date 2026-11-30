-- Prove2me | solution 1 for V7.failed_upperModelGuard_lt_trueScale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:18.026426+00:00
-- url     : https://prove2.me/submissions/ee8b4927-2a72-4cb0-a350-9c1c8219dd9a

import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_47.hex_89.Def_V7_Proofs_GuardAdapters
import Theorems.hex_d7.hex_49.Thm_V7_upperModelGuard_of_scale_ge

set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution {p L M : ℝ} (hp : 1 < p)
    (inst : PositiveInstance p d x0) (hL : inst.L = L)
    (x y : Point d) (hfail : ¬ UpperModelGuard p M inst.oracle x y) :
    M < L := by
  by_contra hnot
  exact hfail (upperModelGuard_of_scale_ge hp inst (le_of_not_gt hnot) hL x y)
end V7
