-- Prove2me | solution 1 for QEC.Coding.FiberBundle.hammingWeight_horizontalComponent_eq_sum_fibers
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T05:54:13.463409+00:00
-- url     : https://prove2.me/submissions/0eec6a56-197d-48e3-9d5c-507b17ae56b5

import Definitions.hex_3c.hex_14.Def_QEC_Coding_FiberBundle_Distance
import Definitions.hex_2d.hex_fd.Def_QEC_Coding_FiberBundle_RandomBase_Expansion
import Definitions.hex_60.hex_1e.Def_QEC_Coding_FiberBundle_RandomTwist
import Definitions.hex_f5.hex_14.Def_QEC_Coding_FiberBundle_CohomologyDistance
import Theorems.hex_a7.hex_f2.Thm_QEC_Coding_FiberBundle_hammingWeight_eq_sum_indicator

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u
namespace QEC.Coding.FiberBundle
theorem _root_.solution
    {baseZero baseOne fiberZero fiberOne : Type u}
    [Fintype baseOne] [Fintype fiberZero]
    (x : Word (ZMod 2) (QubitIndex baseZero baseOne fiberZero fiberOne)) :
    HammingWeight (horizontalComponent x) =
      ∑ b : baseOne, HammingWeight (horizontalFiber x b) := by
  classical
  rw [hammingWeight_eq_sum_indicator, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [hammingWeight_eq_sum_indicator]
  rfl
end QEC.Coding.FiberBundle
