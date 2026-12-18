-- Prove2me | solution 2 for PositivityTheory.RgBcC.rmHol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T10:40:52.006354+00:00
-- url     : https://prove2.me/submissions/81e7836e-75aa-408f-b1e4-bb0d96f1648e

import Definitions.hex_e8.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_HasDerivAtInvLine
import Definitions.hex_25.hex_d2.Def_P2M_RgBcC_ExtLExpand_7be38e40fc73
import Definitions.hex_6a.hex_4a.Def_P2M_ArchDetOneAddSingle
import Definitions.hex_bd.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_RmAnti
import Theorems.hex_0b.hex_e0.Thm_PositivityTheory_RgBcC_Cxd2_atDer
import Theorems.hex_fc.hex_7f.Thm_PositivityTheory_RgBcC_Cxd2_atTrace
import Theorems.hex_46.hex_66.Thm_PositivityTheory_RgBcC_Cxd2_rmHol_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgBcC
namespace PositivityTheory.RgBcC
theorem _root_.solution : RmHol := Cxd2.rmHol_of Cxd2.atTrace Cxd2.atDer
end PositivityTheory.RgBcC
