-- Prove2me | Definitions.hex_6b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepRegionKernelDiagonalBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepRegionKernelDiagonalBoundStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T01:49:32.689843+00:00
-- url     : https://prove2.me/theorems/6b625159-2a19-5894-a502-396b8399fda8
-- title:
--   Deep Region Kernel Diagonal Bound Statement
-- statement:
--   Definitions and structural lemmas for Deep Region Kernel Diagonal Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DeepRegionKernelDiagonalBoundStatement.lean

import Mathlib
import Definitions.hex_16.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepRegionKernelDiagonalBound
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_3b.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DeepKernelBound
import Definitions.hex_9f.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DeepSetBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff


