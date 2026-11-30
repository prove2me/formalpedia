-- Prove2me | Definitions.hex_ea.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PtBoundOfDecGap
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_PtBoundOfDecGap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:55:52.474801+00:00
-- url     : https://prove2.me/theorems/ea736a75-747c-52cd-a09a-493d3bfc4ad8
-- title:
--   Pt Bound Of Dec Gap
-- statement:
--   Definitions and structural lemmas for Pt Bound Of Dec Gap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PtBoundOfDecGap.lean

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_CuspFrame
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_d0.hex_f0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_PointwiseKernelBound
import Definitions.hex_f1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsAutIdemElementary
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
namespace GlobalTheory.Deep
end GlobalTheory.Deep


