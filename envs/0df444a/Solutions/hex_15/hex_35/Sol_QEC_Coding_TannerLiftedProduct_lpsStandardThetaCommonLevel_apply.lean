-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsStandardThetaCommonLevel_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T07:23:03.28539+00:00
-- url     : https://prove2.me/submissions/1a8aeb23-c135-49ae-a836-2599d0b9b2a7

import Definitions.hex_e6.hex_e5.Def_QEC_Coding_ExpanderCodes_LPSThetaCuspFactorization
import Definitions.hex_87.hex_c9.Def_QEC_Coding_ExpanderCodes_LPSThetaModularForm
import Definitions.hex_de.hex_2f.Def_QEC_Coding_ExpanderCodes_LPSModularTraceBridge
import Definitions.hex_86.hex_dd.Def_QEC_Coding_ExpanderCodes_LPSThetaCuspidalRemainder

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (q : ℕ) (hq : 0<q) (z : ℍ) :
    lpsStandardThetaCommonLevel q hq z=lpsStandardTheta q z := rfl
end QEC.Coding.TannerLiftedProduct
