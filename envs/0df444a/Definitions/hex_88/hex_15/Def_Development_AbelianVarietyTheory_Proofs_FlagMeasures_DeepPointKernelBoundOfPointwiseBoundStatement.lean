-- Prove2me | Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepPointKernelBoundOfPointwiseBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepPointKernelBoundOfPointwiseBoundStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T03:41:50.702252+00:00
-- url     : https://prove2.me/theorems/88154d4a-bd1d-5a6a-a232-65e9181d2e73
-- title:
--   Deep Point Kernel Bound Of Pointwise Bound Statement
-- statement:
--   Definitions and structural lemmas for Deep Point Kernel Bound Of Pointwise Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DeepPointKernelBoundOfPointwiseBoundStatement.lean

import Mathlib
import Definitions.hex_e9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepPointKernelBoundOfPointwiseBound
import Definitions.hex_3d.hex_8b.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_RowsFinC
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_CuspFrame
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_3b.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DeepKernelBound
import Definitions.hex_bf.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CuspidalFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep
open scoped InnerProductSpace ContDiff


