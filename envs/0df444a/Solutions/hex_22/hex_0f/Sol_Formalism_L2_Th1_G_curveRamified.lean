-- Prove2me | solution 1 for Formalism.L2.Th1.G.curveRamified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:50:22.823963+00:00
-- url     : https://prove2.me/submissions/f3e33c70-5324-45a8-aa61-8bbb1e7bf529

import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_56.hex_bc.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_InverseEndoIntegralHolds
import Definitions.hex_38.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveFormalFirstLevelHolds
import Definitions.hex_c5.hex_31.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Several
import Definitions.hex_d3.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Kernel
import Definitions.hex_63.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_ConstantCoeffCMulSqSum
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Theorems.hex_d9.hex_90.Thm_Formalism_L2_Th1_G_invEndInt
import Theorems.hex_84.hex_cf.Thm_Formalism_L2_Th1_G_adjUnitNorm
import Theorems.hex_48.hex_78.Thm_Formalism_L2_Th1_G_ramifiedShape
import Theorems.hex_d0.hex_3e.Thm_Formalism_L2_Th1_G_CurveRamified_of_shape


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
namespace Formalism.L2.Th1.G
theorem _root_.solution : CurveRamified := CurveRamified_of_shape ramifiedShape adjUnitNorm invEndInt
end Formalism.L2.Th1.G
