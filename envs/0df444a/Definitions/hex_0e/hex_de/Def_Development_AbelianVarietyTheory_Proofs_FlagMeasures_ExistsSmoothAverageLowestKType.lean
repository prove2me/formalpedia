-- Prove2me | Definitions.hex_0e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmoothAverageLowestKType
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmoothAverageLowestKType
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:30:28.691244+00:00
-- url     : https://prove2.me/theorems/0ede9c4c-96c2-5233-b982-acad4b0e3e4a
-- title:
--   Exists Smooth Average Lowest KType
-- statement:
--   Definitions and structural lemmas for Exists Smooth Average Lowest KType, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSmoothAverageLowestKType.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_7e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletedTensorDiscreteSeriesIrreducibleFormalDe
import Definitions.hex_91.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingEntriesInf
import Definitions.hex_c4.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmoothAverageEqOfMemLowKSub
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtCompletedTensorOrbitSmoothAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.StepAverage
end GlobalTheory.StepAverage


