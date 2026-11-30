-- Prove2me | Definitions.hex_7e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletedTensorDiscreteSeriesIrreducibleFormalDe
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletedTensorDiscreteSeriesIrreducibleFormalDe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:25:06.493418+00:00
-- url     : https://prove2.me/theorems/7eb4cf9f-abfe-59af-8fdf-0da909ef43c7
-- title:
--   Completed Tensor Discrete Series Irreducible Formal De
-- statement:
--   Definitions and structural lemmas for Completed Tensor Discrete Series Irreducible Formal De, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CompletedTensorDiscreteSeriesIrreducibleFormalDe.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_35.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsURepTensor
import Definitions.hex_25.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFdegGOfTotal
import Definitions.hex_02.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIrrAndDenseOfIsFdegG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
namespace GlobalTheory.Dec
end GlobalTheory.Dec


