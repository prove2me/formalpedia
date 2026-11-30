-- Prove2me | Definitions.hex_98.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LogSingularValuesEuclidNormCartanProperties
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LogSingularValuesEuclidNormCartanProperties
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:34:28.166761+00:00
-- url     : https://prove2.me/theorems/98cd39a6-1bfc-5e86-93c4-aefc6a12ea10
-- title:
--   Log Singular Values Euclid Norm Cartan Properties
-- statement:
--   Definitions and structural lemmas for Log Singular Values Euclid Norm Cartan Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LogSingularValuesEuclidNormCartanProperties.lean

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_59.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DFactsHolds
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
noncomputable section
namespace GlobalTheory.Count.CartanSize
open GlobalTheory.Count.Cartan
end GlobalTheory.Count.CartanSize


