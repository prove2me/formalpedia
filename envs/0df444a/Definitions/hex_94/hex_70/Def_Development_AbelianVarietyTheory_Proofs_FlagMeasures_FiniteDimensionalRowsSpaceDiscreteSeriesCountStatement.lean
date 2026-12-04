-- Prove2me | Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDimensionalRowsSpaceDiscreteSeriesCountStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDimensionalRowsSpaceDiscreteSeriesCountStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T03:44:37.619422+00:00
-- url     : https://prove2.me/theorems/9470df00-ea9a-567c-b5ef-6147b1bb9601
-- title:
--   Finite Dimensional Rows Space Discrete Series Count Statement
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Rows Space Discrete Series Count Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteDimensionalRowsSpaceDiscreteSeriesCountStatement.lean

import Mathlib
import Definitions.hex_90.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDimensionalRowsSpaceDiscreteSeriesCount
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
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


