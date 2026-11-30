-- Prove2me | Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepBound
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:11:13.027608+00:00
-- url     : https://prove2.me/theorems/bdd03d1a-8ad7-48e6-b78d-6d4cc3772a13
-- title:
--   Step Bound
-- statement:
--   Definitions and structural lemmas for Step Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StepBound.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_34.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormLeOfMeanZero
import Definitions.hex_52.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalSubspaceClosedRightTranslationStableStatement
import Definitions.hex_d5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RepresentativeValuesVectorVariationUnipotentOrbiStatement
import Definitions.hex_1e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousRepresentativePropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.DeepStep
end GlobalTheory.DeepStep


