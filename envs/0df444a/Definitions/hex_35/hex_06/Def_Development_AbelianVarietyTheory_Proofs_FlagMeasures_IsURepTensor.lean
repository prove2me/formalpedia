-- Prove2me | Definitions.hex_35.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsURepTensor
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsURepTensor
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:15:49.320759+00:00
-- url     : https://prove2.me/theorems/35063150-66d5-54db-be50-aac16849a20f
-- title:
--   Is URep Tensor
-- statement:
--   Definitions and structural lemmas for Is URep Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsURepTensor.lean

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommutantScalar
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
namespace GlobalTheory.HilbTensorUnitary
open GlobalTheory.HilbTensorRep
end GlobalTheory.HilbTensorUnitary


