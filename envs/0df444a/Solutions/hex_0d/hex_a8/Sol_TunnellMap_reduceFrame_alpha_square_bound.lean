-- Prove2me | solution 1 for TunnellMap.reduceFrame_alpha_square_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T17:24:52.14037+00:00
-- url     : https://prove2.me/submissions/c0344706-c1b7-4e5f-952a-5edcf64b8173

import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Definitions.hex_81.hex_3e.Def_TunnellMap_ReducedBasisBound
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Theorems.hex_f5.hex_84.Thm_TunnellMap_isLagrangeGaussReduced_reduceFrame
import Theorems.hex_cb.hex_0b.Thm_TunnellMap_OrderedGenerator_reduced_alpha_square_bound


set_option autoImplicit true
open TunnellMap
open OrderedGenerator
variable {p : Triple}
namespace TunnellMap
theorem _root_.solution (F : OrthogonalFrame p) :
    3 * alpha (reduceFrame F) ^ 2 ≤ 4 * dot p p :=
  reduced_alpha_square_bound _ (isLagrangeGaussReduced_reduceFrame F)
end TunnellMap
