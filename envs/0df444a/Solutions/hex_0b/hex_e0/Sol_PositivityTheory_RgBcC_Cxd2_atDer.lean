-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxd2.atDer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:24:39.489159+00:00
-- url     : https://prove2.me/submissions/9fe17159-e1e3-43d4-9c92-0567395087a9

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_AtTraceT
import Definitions.hex_6a.hex_4a.Def_P2M_ArchDetOneAddSingle
import Theorems.hex_e2.hex_25.Thm_P2M_PositivityTheory_RgBcC_Cxd2_Der_atDer__8e7fb4d737d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxd2
namespace PositivityTheory.RgBcC.Cxd2
theorem _root_.solution : AtDer := Der.atDer'
end PositivityTheory.RgBcC.Cxd2
