-- Prove2me | Definitions.hex_0e.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_Weights
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_Weights
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:26:31.976815+00:00
-- url     : https://prove2.me/theorems/0e88bb74-0491-46e7-b3a4-b67f0889c4bb
-- title:
--   Weights
-- statement:
--   Definitions and structural lemmas for Weights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddWeightCycles/Weights.lean

import Definitions.hex_8b.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.BlockEvaluationBounds
open BlockInvariants BlockInvariants.AlternatingWeights
namespace AlternatingWeights
variable {L : Type} [Field L] [NumberField L]
end AlternatingWeights
open AlternatingWeights
end PositivityTheory.KB.BlockEvaluationBounds
end


