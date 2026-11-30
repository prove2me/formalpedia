-- Prove2me | solution 1 for V7.upperModelGuard_iff_historical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:06:20.287078+00:00
-- url     : https://prove2.me/submissions/16f3edc3-3f12-419d-8e3e-cccb4fbe0da9

import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_47.hex_89.Def_V7_Proofs_GuardAdapters
import Theorems.hex_67.hex_e5.Thm_O3_upperModelGuard_holds_iff


set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution (p M : ℝ) (oracle : PairOracle d)
    (x y : Point d) :
    UpperModelGuard p M oracle x y ↔
      (O3.upperModelGuard (oracle.value x) (oracle.value y)
        (pairing (oracle.gradient x) (y - x))
        ((lpNorm p (y - x)) ^ (2 : ℕ)) M).Holds := by
  rw [O3.upperModelGuard_holds_iff]
  rfl
end V7
