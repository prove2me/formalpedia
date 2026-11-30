-- Prove2me | solution 1 for QEC.Coding.BalancedProduct.PKDistance.cyclicPrefix_cyclicDifference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T07:18:56.072957+00:00
-- url     : https://prove2.me/submissions/24d69f73-22af-447e-9b47-4b2cc87dde61

import Definitions.hex_79.hex_60.Def_QEC_Coding_BalancedProduct_HorizontalSubsystem
import Definitions.hex_46.hex_cc.Def_QEC_Coding_BalancedProduct_LiftedProductDuality
import Definitions.hex_48.hex_79.Def_QEC_Coding_BalancedProduct_TannerExpansion
import Definitions.hex_60.hex_fc.Def_QEC_Coding_CodeReduction_Classical_Distance
import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
import Definitions.hex_d5.hex_2d.Def_QEC_Coding_FiberBundle_HomologyRepresentatives
import Definitions.hex_5b.hex_17.Def_QEC_Coding_BalancedProduct_PKDistance
import Theorems.hex_4c.hex_dd.Thm_QEC_Coding_BalancedProduct_PKDistance_cyclicPrefix_add_shift
import Theorems.hex_37.hex_b7.Thm_QEC_Coding_BalancedProduct_PKDistance_cyclicPrefix_add
import Theorems.hex_3b.hex_12.Thm_QEC_Coding_BalancedProduct_PKDistance_cyclicPrefix_cyclicShift

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.PKDistance
open QEC.Coding
universe u v w
namespace QEC.Coding.BalancedProduct.PKDistance
theorem _root_.solution
    {I : Type u} {G : Type v} [Group G]
    (x : G) (t : Nat) (z : Word (ZMod 2) (I × G)) :
    cyclicPrefix x t (z + cyclicShift x z) =
      z + cyclicShift (x ^ t) z := by
  rw [cyclicPrefix_add, cyclicPrefix_cyclicShift,
    cyclicPrefix_add_shift]
end QEC.Coding.BalancedProduct.PKDistance
