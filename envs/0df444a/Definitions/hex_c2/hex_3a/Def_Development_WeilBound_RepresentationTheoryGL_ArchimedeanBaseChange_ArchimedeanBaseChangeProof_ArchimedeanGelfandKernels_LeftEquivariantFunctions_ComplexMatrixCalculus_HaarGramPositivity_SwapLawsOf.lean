-- Prove2me | Definitions.hex_c2.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_SwapLawsOf
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_SwapLawsOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T16:29:40.830348+00:00
-- url     : https://prove2.me/theorems/c23acc19-63cb-53db-a391-f26b351f7461
-- title:
--   Swap Laws Of
-- statement:
--   Definitions and structural lemmas for Swap Laws Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/SwapLawsOf.lean

import Definitions.hex_1c.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffConjTranspose
import Definitions.hex_64.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_EpowMulOfKill
import Definitions.hex_c2.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_GramStrictPos
import Definitions.hex_30.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_AdjointInv
import Theorems.hex_35.hex_5a.Thm_P2M_PositivityTheory_RgBcC_frCont__66d37cb0f934
import Theorems.hex_1b.hex_b7.Thm_P2M_PositivityTheory_RgBcC_frIso__948755b63f9c
import Theorems.hex_d5.hex_25.Thm_P2M_PositivityTheory_RgBcC_frMulK__e7e4dd6ac1c6
import Theorems.hex_2e.hex_83.Thm_P2M_PositivityTheory_RgBcC_frOne__46b8f02b42cb
import Theorems.hex_a4.hex_fc.Thm_PositivityTheory_RgBcC_avg_of
import Theorems.hex_9b.hex_0c.Thm_PositivityTheory_RgBcC_eigProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.RgBcC
example : EigProd := eigProd
example : MatrixFrechetDerivativeAtZeroLaws → Avg := avg_of
example : MatrixFrechetDerivativeAtZeroLaws → Avg → FrOne := frOne'
example : MatrixFrechetDerivativeAtZeroLaws → Avg → FrMulK := frMulK'
example : MatrixFrechetDerivativeAtZeroLaws → Avg → FrIso := frIso'
example : MatrixFrechetDerivativeAtZeroLaws → Avg → FrCont := frCont'
end PositivityTheory.RgBcC


