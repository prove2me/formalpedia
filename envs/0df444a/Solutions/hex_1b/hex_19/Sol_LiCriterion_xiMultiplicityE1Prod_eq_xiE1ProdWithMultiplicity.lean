-- Prove2me | solution 1 for LiCriterion.xiMultiplicityE1Prod_eq_xiE1ProdWithMultiplicity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:07:01.985854+00:00
-- url     : https://prove2.me/submissions/c54122b3-58ce-463b-8865-481261a42aac

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_3b.hex_92.Def_Hadamard_General
import Definitions.hex_d7.hex_8b.Def_Lc_LiCriterion_HadamardBridge

set_option autoImplicit false
open Complex
open LiCriterion
namespace LiCriterion
theorem _root_.solution (s : ℂ) :
    xiMultiplicityE1Prod s = xiE1ProdWithMultiplicity s := by
  rfl
end LiCriterion
